```python
from functools import cache
from fractions import Fraction as F
from math import comb
from pathlib import Path
import gzip, json, tempfile
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Refine the same partial-block slices by the rank of the selected trace.
# A slice of rank k is uniformly t-intersecting, t=max(p',2k-m+q').
# Test whether enforcing these actual trace restrictions closes the zero-top gap.
P = Q = 4
D = 17
N = P + Q + D
out = Path(tempfile.mkdtemp(prefix="rank-slices17-"))

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if t == 0:
        return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def B(d,p,q):
    if min(p,q) == 0:
        return K(d+p+q,max(p,q))
    s = d//2
    return 2*max(L(p+2*r,r)*L(q+2*(s-r),s-r) for r in range(s+1))

def U(d,p,q):
    return upper(d,min(p,q),max(p,q))

@cache
def upper(d,p,q):
    n = d+p+q
    if not p:
        return K(n,q)
    if p == 1:
        return K(n-1,q)
    s = d//2
    base = B(d,p,q)
    h = min(K(n,p+q), (K(n,p)*K(n,q)) >> n)
    single = base
    for r in range(max(0,s-q),min(s,p)+1):
        for x,y,i,t in ((p+2*r,q+2*(s-r)+1,r,s-r),
                        (q+2*(s-r),p+2*r+1,s-r,r)):
            single = max(single,L(x,i)*L(y,t)+sum(
                max(C(x-1,j-1)*C(y,t+1),C(x,j)*C(y-1,t)) for j in range(i+1)))
    box = sum(C(p,a)*C(q,b)*U(d-2*a-2*b,2*a,2*b)
              for a in range(min(s,p)+1) for b in range(min(q,s-a-1)+1))
    h = min(h,max(single,box))
    if d >= 3 and h > base:
        h = min(h,U(d,p-1,q)+U(d-2,p+1,q),
                  U(d,p,q-1)+U(d-2,p,q+1))
    assert h >= base
    return h

@cache
def uniform(m,p,q,k):
    if not p <= k <= m-q:
        return 0
    t = max(p,2*k-m+q)
    if t <= max(0,2*k-m):
        return C(m,k)
    return max(sum(C(t+2*r,i)*C(m-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range(min(k-t,(m-t)//2)+1))

@cache
def forbidden_ratio(m,p,q,k,l):
    # For A in level k, an l-set whose complement contains k-h+1
    # elements of A is forbidden. Apply Theorem 2.2 to the j-shadow
    # of the k-family and then normalized LYM to size m-l.
    # Return forbidden l-sets per selected k-set. Take the stronger of
    # the argument for the sets and the same argument for complements.
    def one(p,q,k,l):
        h = max(p,k+l-m+q)
        if h <= max(0,k+l-m):
            return F(0)
        t = max(p,2*k-m+q)
        j = min(t,h-1)
        return F(C(m,l)*C(2*k-t,k-j), C(m,k-j)*C(2*k-t,k))
    return max(one(p,q,k,l),one(q,p,m-k,m-l))

z = np.arange(1<<D,dtype=np.int32)
rank = np.zeros(len(z),dtype=np.int16)
peak = rank.copy()
for j in range(1,D+1):
    rank += (z >> (j-1)) & 1
    np.maximum(peak,2*rank-j,out=peak)
left8 = np.fromiter(((x & 255).bit_count() for x in range(1<<D)),dtype=np.int16)
right8 = np.fromiter(((x >> 9).bit_count() for x in range(1<<D)),dtype=np.int16)

cells, caps, weight, known = [], [], [], []
for a in range(P+1):
    for b in range(Q+1):
        if a+b >= 8:
            continue
        good = (peak >= 2*a) & (peak >= 2*rank+2*b-D)
        hist = np.bincount(rank[good],minlength=D+1)
        pm = (left8 >= 4+a) & (right8 <= 4-b)
        assert not np.any(pm & ~good)
        ph = np.bincount(rank[pm],minlength=D+1)
        for k,ct in enumerate(hist):
            if ct:
                cells.append((a,b,k))
                caps.append(int(ct))
                weight.append(C(P,a)*C(Q,b))
                known.append(int(ph[k]))
base = B(D,P,Q)
assert sum(x*w for x,w in zip(known,weight)) == base-2 == 1260870

def experiment(floor,shadows):
    # Each row is stored in integer units, even if its discovery uses floats.
    records, rr, cc, vv, hh = [], [], [], [], []
    def add(tag,parts,rhs):
        if sum(mult*sum(caps[i]*v for i,v in group)
               for mult,group in parts) <= rhs:
            return
        idx = len(records)
        scale = max(1,rhs)
        records.append((tag,parts,rhs))
        for mult,group in parts:
            for i,v in group:
                rr.append(idx); cc.append(i); vv.append(mult*v*caps[i]/scale)
        hh.append(rhs/scale)

    for i in range(P+1):
        for j in range(Q+1):
            for u in range(i+1):
                for v in range(j+1):
                    m,p,q = N-i-j,P-i+2*u,Q-j+2*v
                    tag = (i,j,u,v)
                    groups = {}
                    for col,(a,b,k) in enumerate(cells):
                        coef = C(P-i,a-u)*C(Q-j,b-v)
                        if coef:
                            lev = P-a+k+b-(i-u+v)
                            groups.setdefault(lev,[]).append((col,coef))
                    if not groups:
                        continue
                    d = m-p-q
                    if i+j:
                        h = (B if floor else U)(d,p,q)
                        add((tag,"total"),[(1,g) for g in groups.values()],h)
                    rk = {k:uniform(m,p,q,k) for k in groups}
                    for k,g in groups.items():
                        add((tag,"rank",k),[(1,g)],rk[k])
                    if not shadows:
                        continue
                    for k,g in groups.items():
                        if not rk[k]:
                            continue
                        for l,bg in groups.items():
                            if not rk[l]:
                                continue
                            alpha = forbidden_ratio(m,p,q,k,l)
                            if not alpha or alpha*rk[k]+rk[l] <= C(m,l):
                                continue
                            num,den = alpha.numerator,alpha.denominator
                            add((tag,"shadow",k,l),[(num,g),(den,bg)],den*C(m,l))

    def lhs(parts,x):
        return sum(mult*sum(v*x[i] for i,v in g) for mult,g in parts)
    assert all(lhs(parts,known) <= h for tag,parts,h in records)
    A = coo_matrix((vv,(rr,cc)),shape=(len(records),len(cells))).tocsr()
    res = linprog(-np.asarray(weight)*np.asarray(caps)/base,A_ub=A,b_ub=hh,
                  bounds=(0,1),method="highs-ds",options={"time_limit":80})
    assert res.success,res.message
    cover = [F(0)]*len(cells)
    obj = F(0)
    cert = []
    for (tag,parts,h),z in zip(records,-res.ineqlin.marginals):
        if z <= 0:
            continue
        y = F(float(z)*base).limit_denominator(10**8)/max(1,h)
        if not y:
            continue
        obj += y*h
        cert.append((tag,str(y)))
        for mult,g in parts:
            for ix,coef in g:
                cover[ix] += y*mult*coef
    deficits = [max(F(0),w-c) for w,c in zip(weight,cover)]
    obj += sum(c*z for c,z in zip(caps,deficits))
    rounded = [min(c,max(0,int(np.floor(t*c+1e-7)))) for t,c in zip(res.x,caps)]
    if not all(lhs(parts,rounded)<=h for tag,parts,h in records):
        rounded = [min(c,max(0,int(np.floor(t*c-1e-7)))) for t,c in zip(res.x,caps)]
    assert all(lhs(parts,rounded)<=h for tag,parts,h in records)
    val = sum(w*x for w,x in zip(weight,rounded))
    label = ("product-floor" if floor else "independently-certified")+("-shadow" if shadows else "-rank")
    print(label,"cells",len(cells),"rows",len(records),"dual rows",len(cert),
          "verified upper floor",int(obj),"signed gap",int(obj)-base,
          "integer feasible count weight (NOT a family)",val,flush=True)
    with gzip.open(out/(label+".json.gz"),"wt") as f:
        json.dump({"cells":cells,"cap":caps,"B":base,"row_dual":cert,
                   "box_dual":[str(x) for x in deficits],"dual_value":str(obj),
                   "integer_counts":rounded,"count_weight":val},f,separators=(",",":"))
    return int(obj),val

for floor,shadows in ((False,False),(False,True),(True,True)):
    experiment(floor,shadows)
print("Exact dual and primal records:",str(out))
```
