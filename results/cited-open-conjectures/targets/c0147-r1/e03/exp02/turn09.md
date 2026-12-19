```python
from collections import Counter
from itertools import accumulate, combinations
from math import prod

# Same rectangle at k=5. For r>=4 write C=q^r F_r U_r, where
# F_r=[r]!^2 prod_{j=5}^r [r+5+j]. Seek an all-r certificate.
k = 5
ofs = ((6,7,8,9),(2,7,8,9),(1,4,8,9),(1,2,6,9),(1,2,3,8),(1,2,3,4))
elem = [Counter(map(sum,combinations(range(k),s))) for s in range(k+1)]

def clean(d):
    return {i:v for i,v in d.items() if v}

def binfactor(p,shift):
    a = Counter(p)
    for (i,j,h),v in p.items():
        a[i+shift[0],j+shift[1],h+shift[2]] -= v
    return clean(a)

# Exact two-variable Macdonald inverse row, as in turns 6 and 8.
# After removing F_r and the sign, the s-th weight is
# e_s(Q) prod_{a in ofs[s]}[r+a], Q=(1,q,q^2,q^3,q^4).
identity = Counter()
for s,aa in enumerate(ofs):
    p = {(0,0,i):(-1)**s*v for i,v in elem[s].items()}
    for h in aa:
        p = binfactor(p,(1,0,h))
    for h in range(1,5):
        p = binfactor(p,(0,1,h-s))
        p = binfactor(p,(1,1,h+s))
    identity.update(p)
assert not clean(identity)

# Compute initial U_r independently using the three grouped branching
# strips. Its reciprocity degree is 14r+26 after removing q^r and F_r.
def interval(f,start,n,h):
    for i in range(start,start+n):
        f[i] += h

def times(p,f):
    for j,h in f.items():
        if not h or j>=len(p):
            continue
        assert j>0
        if h>0:
            for _ in range(h):
                p[j:] = [x-y for x,y in zip(p[j:],p)]
        else:
            for _ in range(-h):
                if j==1:
                    p = list(accumulate(p))
                else:
                    for i in range(j,len(p)):
                        p[i] += p[i-j]
    return p

def Ffactors(r):
    f = Counter()
    interval(f,1,r,2)
    interval(f,r+10,r-4,1)
    return f

def Ustrip(r):
    end = 8*r+13
    out = [0]*(end+1)
    for i,j,sign in ((r,r,1),(r+1,r,-1),(r+1,r+1,1)):
        for a in range(r,2*r+1):
            b = i+j-a
            if not (0<=b<=r and b<=j<=i<=a):
                continue
            f = Counter()
            for row,old,new in ((0,a,2*r),(1,b,r)):
                if old!=new:
                    for lo,hi,leg in ((1,b,1-row),(r+1,old,0)):
                        for col in range(lo,hi+1):
                            v,w = old-col,new-col
                            f.update((v+k*(leg+1),w+1+k*leg))
                            f.subtract((v+1+k*leg,w+k*(leg+1)))
            m,l = i-b,j-b
            interval(f,1,a-b,1)
            interval(f,k,a-b,-1)
            f[m-l+1] += 1
            interval(f,k,m,1)
            interval(f,k-1,l,1)
            interval(f,1,m+1,-1)
            interval(f,1,l,-1)
            t = times([1]+[0]*(end-l),f)
            out[l:] = [v+sign*w for v,w in zip(out[l:],t)]
    h = Counter()
    interval(h,k,r,2)
    interval(h,r+2*k,r,1)
    h.subtract(Ffactors(r))
    h[1] -= sum(h.values())
    out = times(out,h)
    assert not any(out[:r]) and out[r]==1
    half = out[r:]
    return half+half[-2::-1]

# Rationality bound, not a guessed recurrence. Set R=r-4 and
# W_R=q^(3R)U_(R+4). With f_s=[z^(r-s)]s_(r^3)[(1+z)Q],
# complementing in (r^5) gives q^(-2r+4s) times the sum over beta
# of s_beta(Q)*s_(r,r,beta)(Q), |beta|=r-s. Longer beta vanish.
# Two Schur creation operators have commutation factor 1-v/u.
# By ordinary Cauchy, q^(2r-4s) f_s is therefore
# sum_{i,j} (-1)^(i+j) e_i(Q)e_j(Q) h_(r-s-i-j)(QQ) *
# (h_(r+i)(Q) h_(r+j)(Q) - h_(r+i+1)(Q) h_(r+j-1)(Q)).
# The two h's in parentheses and four inverse-row factors together
# have degree <=12 in q^R. The delayed QQ series is proper in z:
# the delay s+i+j-4 is <=11<25, and shifting ahead preserves properness.
# Thus sum_R W_R z^R is proper with denominator dividing "upper".
mult = (1,2,3,4,5,4,3,2,1)
upper = {d:max(mult[d-j] for j in range(13) if 0<=d-j<=8)
         for d in range(21)}
B = sum(upper.values())
print("proven upper denominator degree:",B,flush=True)

# Check the creation expression independently at the exact integer q=2.
def hom(weights,n):
    a = [1]+[0]*n
    for w in weights:
        for i in range(1,n+1):
            a[i] += w*a[i-1]
    return a
Q = [2**i for i in range(5)]
hh = hom(Q,B+20)
hh2 = hom([v*w for v in Q for w in Q],B+20)
e2 = [sum(v*2**i for i,v in p.items()) for p in elem]
def evalcheck(r,p):
    z = 0
    for s,aa in enumerate(ofs):
        v = 0
        for i in range(6):
            for j in range(6):
                b = r-s-i-j
                if b>=0:
                    v += ((-1)**(i+j)*e2[i]*e2[j]*hh2[b]*
                          (hh[r+i]*hh[r+j]-hh[r+i+1]*hh[r+j-1]))
        z += ((-1)**s*e2[s]*prod(2**(r+a)-1 for a in aa)*2**(4*s)*v)
    val = 0
    for a in reversed(p):
        val = 2*val+a
    assert (val<<(3*r)) == z

samples = []
rows = []
for R in range(B+3):
    p = Ustrip(R+4)
    evalcheck(R+4,p)
    samples.append(p)
    rows.append({j+3*R:v for j,v in enumerate(p) if v})
for d,m in upper.items():
    for _ in range(m):
        for t in range(len(rows)-1,0,-1):
            a = rows[t]
            for j,v in rows[t-1].items():
                a[j+d] = a.get(j+d,0)-v
            rows[t] = clean(a)
assert not any(rows[B:])
while not rows[-1]:
    rows.pop()

def divz(rows,h):
    q = []
    prev = {}
    for a in rows:
        cur = dict(a)
        for j,v in prev.items():
            cur[j+h] = cur.get(j+h,0)+v
        prev = clean(cur)
        q.append(prev)
    return None if q[-1] else q[:-1]

den = upper.copy()
for h in den:
    while den[h]:
        res = divz(rows,h)
        if res is None:
            break
        rows = res
        den[h] -= 1
den = {h-3:m for h,m in den.items() if m}
num = {(t,j-3*t):v for t,row in enumerate(rows) for j,v in row.items()}
assert min(den)>=0 and min(j for t,j in num)>=0 and len(rows)<=sum(den.values())
print("reduced shifted U series: denominator, numerator terms, z-degree:",
      den,len(num),len(rows)-1,flush=True)

# Clear partial-fraction residues with (1-q)^M*S, exactly as at k=4.
M = sum(den.values())-1
S = {d:max((den.get(h-d,0)+den.get(h+d,0)+m-1 for h,m in den.items()
            if h-d in den or h+d in den),default=0)
     for d in range(2,max(den)-min(den)+1)}
sdeg = sum((d-1)*m for d,m in S.items())
lo = min([0]+[min(j-h*t for t,j in num)+sum((h-i)*m for i,m in den.items() if i<h)
              for h in den])
hi = max([82+sdeg]+[M+sdeg+max(j-h*t for t,j in num)-sum((i-h)*m for i,m in den.items() if i>h)
                     for h in den])
K = hi-lo+1
L = M-1+max(den.values())-1
used = Counter()
for d,m in sorted(S.items(),reverse=True):
    for _ in range(m):
        j = d
        while used[j]>=2:
            j += d
        used[j] += 1
cutoff = max(used)
print("smoothing, degree, factorial cutoff, lo,hi,K,L:",S,sdeg,cutoff,lo,hi,K,L,flush=True)
assert K+4>=cutoff and 82+sdeg<2*(K+lo)

def smooth(p):
    for d,m in S.items():
        for _ in range(m):
            cum = list(accumulate(p+[0]*(d-1)))
            p = cum[:d]+[a-b for a,b in zip(cum[d:],cum)]
    return p

def actual(r,p):
    f = Ffactors(r)
    deg = sum((j-1)*m for j,m in f.items())
    f[1] -= sum(f.values())
    return times([0]*r+p+[0]*deg,f)

slopes = [h for h,m in den.items() for _ in range(m)]
prev = [[] for _ in slopes]
byrow = {}
for (t,j),v in num.items():
    byrow.setdefault(t,{})[j] = v
rows = []
finite = Counter()
for R in range(K+L+1):
    p = [0]*(14*R+83)
    for j,v in byrow.get(R,{}).items():
        p[j] += v
    for a,h in enumerate(slopes):
        old = prev[a]
        p = p[:h]+[x+y for x,y in zip(p[h:],old)]+p[h+len(old):]
        prev[a] = p
    assert len(p)==14*R+83 and p==p[::-1]
    if R<len(samples):
        assert p==samples[R]
    if min(p)<0:
        c = actual(R+4,p)
        if min(c)<0:
            d = next(i for i,v in enumerate(c) if v<0)
            print("COUNTEREXAMPLE r,k,d,C =",R+4,5,d,c[d],flush=True)
            raise SystemExit
        print("negative core only at r =",R+4,flush=True)
    finite["core degrees"] += len(p)
    finite["core zeros"] += p.count(0)
    if R>=K:
        rows.append(smooth(p))
print("direct core counts through r =",K+L+4,dict(finite),flush=True)

def heads(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

stats = Counter()
bad = []
def rec(label,v,coord):
    stats[label,(v>0)-(v<0)] += 1
    if v<0 and len(bad)<4:
        bad.append((label,coord,v))

# Partial fractions give total degree <=L in every chamber. Reflection
# about (14R+82+sdeg)/2 means only slopes 0 through 7 are necessary.
for m in range(8):
    for b in range(lo,hi):
        if m==0 and b<0:
            continue
        for a,v in enumerate(heads([p[m*(K+x)+b] for x,p in enumerate(rows)])):
            rec("window",v,(m,b,a))
    xd = [list(heads([rows[x+y][m*(K+x+y)+hi+x] for x in range(L+1-y)]))
          for y in range(L+1)]
    for a in range(L+1):
        for b,v in enumerate(heads([row[a] for row in xd[:L+1-a]])):
            rec("gap",v,(m,a,b))
print("k=5 all-r certificate signs:",dict(stats),
      "negative differences (not counterexamples):",bad,flush=True)
```
