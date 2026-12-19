```python
from itertools import combinations, product
from functools import lru_cache, reduce
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import sympy as sy
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = monotonic()
# Try to lower the universal 5:2 certificate to 12:5 for entire
# periodic families, not just for a fixed list of repeat counts.
B = range(7)
def stable(s):
    return all((a-b)%7 not in (1,6) for a,b in combinations(s,2))
pairs = [s for s in combinations(B,2) if stable(s)]
triples = [s for s in combinations(B,3) if stable(s)]
inv = sy.Matrix([[int(i in s) for s in triples] for i in B]).inv()
reps = []
for pair in pairs:
    # Each color occurs <=3 times; 12*3-7*5=1. Exactly one
    # color occurs twice. Its two positions determine the entire orbit.
    c = inv*sy.Matrix([5-int(i in pair) for i in B])
    assert all(v.is_Integer and v>=0 for v in c)
    columns = [pair]+[s for s,v in zip(triples,c) for _ in range(int(v))]
    assert len(columns)==12
    reps.append(tuple(sum(1<<j for j,s in enumerate(columns) if i in s) for i in B))
V = [sum(1<<a for a in s) for s in combinations(range(12),5)]
idx = {v:i for i,v in enumerate(V)}
FULL = (1<<len(V))-1
# Exact possible endpoint intersections on a length-l path in KG(12,5).
R = [[0]*len(V) for _ in range(7)]
for i,a in enumerate(V):
    by = [0]*6
    for j,b in enumerate(V):
        by[(a&b).bit_count()] |= 1<<j
    for l in range(1,7):
        R[l][i] = sum(by[t] for t in range(6)
                      if (t<=2*(l//2) if l%2 else t>=5-l))
# Independently verify the formula by actually taking walk powers.
reach = 1
for l in range(1,7):
    reach = reduce(int.__or__,(R[1][j] for j in range(len(V)) if reach>>j&1),0)
    assert reach==R[l][0]
sp = {(i,l):tuple(R[l][idx[w[i]]] for w in reps) for i in B for l in range(1,7)}
@lru_cache(maxsize=24000)
def star(arc,L):
    a = [FULL]*len(reps)
    for i,l in zip(arc,L):
        if l!=6:
            a = [x&y for x,y in zip(a,sp[i,l])]
    return tuple(a)
@lru_cache(maxsize=60000)
def hit(x,y,l):
    if not x or not y: return False
    if l==6: return True
    if x.bit_count()>y.bit_count(): x,y=y,x
    while x:
        b=x&-x
        if R[l][b.bit_length()-1]&y: return True
        x-=b
    return False

# Generate just the componentwise minimal eligible lengths of EACH
# parity. All larger lengths of that parity admit every coloring of a
# smaller vector (insert backtracks). Absent edges can first be added
# as arbitrarily long paths. Excursions in the one-/two-hub tree must
# be at least as long as the boundary walk of matching parity.
def critical(m,exc,base):
    cons = {}
    for ids,d in exc:
        v=sum(base[i] for i in ids)
        req=((d if (d-v)%2==0 else 7-d)-v)//2
        if req>0:
            s=sum(1<<(2*i) for i in ids)
            cons[s]=max(req,cons.get(s,0))
    cs=sorted(cons.items(),key=lambda z:(z[0].bit_count(),-z[1]))
    assert all(req<=2 for s,req in cs)
    seen=set()
    low=sum(1<<(2*i) for i in range(m))
    def visit(z,j):
        if z in seen: return
        seen.add(z)
        two=(z>>1)&low
        nz=(z|two)&low
        for t in range(j,len(cs)):
            s,req=cs[t]
            occ=nz&s
            if not occ or (req==2 and not (two&s) and not (occ&(occ-1))):
                while s:
                    b=s&-s
                    yield from visit(z+b,t)
                    s-=b
                return
        tight=0
        for s,req in cs:
            if (nz&s).bit_count()+(two&s).bit_count()==req:
                tight|=s
        if nz&~tight==0:
            yield tuple(base[i]+2*((z>>(2*i))&3) for i in range(m))
    yield from visit(0,0)

def size(E):
    return len({b for a,b,l in E if b>=7}|{a for a,b,l in E if a>=7})+sum(l-1 for a,b,l in E)
def save(D,s,E):
    if s not in D or size(E)<size(D[s]): D[s]=E
found={}
complete=True
for cut in (0,1,2,3):
    left=tuple(B) if not cut else tuple(range(cut+1))
    right=() if not cut else tuple(range(cut,7))+(0,)
    uv=[(i,7) for i in left]+[(i,8) for i in right]+([(7,8)] if cut else [])
    m=len(uv)
    exc=[]
    for group in (range(len(left)),range(len(left),len(left)+len(right))):
        for i,j in combinations(group,2):
            exc.append(((i,j),abs(uv[i][0]-uv[j][0])))
    if cut:
        for i in range(len(left)):
            for j in range(len(left),m-1):
                exc.append(((i,j,m-1),abs(uv[i][0]-uv[j][0])))
    count=0
    parities=0
    for base in product((1,2),repeat=m):
        for L in critical(m,exc,base):
            assert max(L)<=6
            A=star(left,L[:len(left)])
            if not cut:
                s=sum(1<<o for o,x in enumerate(A) if x)
            else:
                C=star(right,L[len(left):-1])
                s=sum(1<<o for o,(x,y) in enumerate(zip(A,C)) if hit(x,y,L[-1]))
            E=tuple((a,b,l) for (a,b),l in zip(uv,L))
            save(found,s,E)
            count+=1
        parities+=1
        if monotonic()-start>200:
            complete=False
            break
    print("cut",cut,"parities",parities,"of",2**m,"critical vectors",count,
          "unoriented signatures so far",len(found),"secs",round(monotonic()-start,1),flush=True)
    if not complete: break

ori={}
for s,E in found.items():
    for a,d in product(B,(-1,1)):
        f=lambda t:(a+d*t)%7 if t<7 else t
        mask=sum(1<<pairs.index(tuple(sorted(map(f,p)))) for o,p in enumerate(pairs) if s>>o&1)
        save(ori,mask,tuple((f(i),f(j),l) for i,j,l in E))
mins=[]
for s in sorted(ori,key=int.bit_count):
    if not any(t&s==t for t in mins): mins.append(s)
print("complete",complete,"oriented critical signatures",len(ori),
      "minimum accepted 12:5 boundary orbits",min(map(int.bit_count,ori)),"of",len(reps),
      "minimal signatures",len(mins),[hex(t) for t in mins[:20]],flush=True)

# Enumerate the SAME six rim color sets once for both sides. Besides
# equal poles, distinct poles may have overlap 4: overlap <=3 leaves
# <=5 colors for both endpoints, which would then coincide, impossible
# across a length-five path in a target of odd girth seven.
glue={4:[],5:[]}
for o,w in enumerate(reps):
    for Q in V:
        if Q&(w[1]|w[6]): continue
        z=(Q,)+w[1:]
        cols=[tuple(j for j in B if z[j]>>a&1) for a in range(12)]
        pair,=[v for v in cols if len(v)==2]
        t=(w[0]&Q).bit_count()
        glue[t].append((o,pairs.index(pair),(w[1]&w[6]).bit_count()))
def modes(a,b):
    return tuple(t for t,opts in glue.items() if any(a>>i&1 and b>>j&1 for i,j,k in opts))

# Exact periodic closure for ANY sequence of locally feasible endpoint
# intersection types, at fixed pole intersection. Each possible tile
# relates 5-subsets of the common available colors solely by intersection.
for t in glue:
    ep=list(combinations(range(2+t),5))
    types=sorted({k for i,j,k in glue[t]})
    mat=[tuple(sum(1<<j for j,y in enumerate(ep) if len(set(x)&set(y))==k) for x in ep) for k in types]
    def mul(A,C):
        return tuple(reduce(int.__or__,(C[j] for j in range(len(ep)) if a>>j&1),0) for a in A)
    states=set(mat)
    for n in (2,3):
        states={mul(a,b) for a in states for b in mat}
    seen=set()
    while states-seen:
        new=states-seen
        assert all(any(row>>j&1 for j,row in enumerate(a)) for a in new)
        seen|=new
        states={mul(a,b) for a in new for b in mat}
    print("pole overlap",t,"endpoint types",types,"relations reached at lengths >=3",
          len(seen),"all have closed assignments",flush=True)

groups={}
for i,a in enumerate(mins):
    for b in mins[i:]:
        groups.setdefault(modes(a,b),[]).append((a,b))
for key,S in groups.items():
    S.sort(key=lambda ab:sum(size(ori[z]) for z in ab))
print("minimal unordered tile pairs by possible pole overlap",
      {str(k):len(v) for k,v in groups.items()},flush=True)
common=set(glue)
for k in groups: common.intersection_update(k)
print("overlaps serving ALL tile pairs",sorted(common),flush=True)

# Price several actual closed patched graphs exactly, especially any
# incompatible tiles. Sector LP uses one six-bit path for both sides,
# then independent conditioned interiors. Verify rational primal masses;
# price the integer lower certificate by a separate max-plus closure.
from collections import defaultdict
polebits=list(product(range(2),repeat=2))
paths=[m for m in product(range(2),repeat=6) if not any(a*b for a,b in zip(m,m[1:]))]
@lru_cache(None)
def inner(l,a,b):
    return [s for s in product(range(2),repeat=l-1)
            if not any(x*y for x,y in zip((a,)+s,s+(b,)))]
def price(word,r):
    n=len(word)*r
    er,cr,eq,cv,cost={},{},[],[],[]
    def add(c,bal,vs):
        j=len(cost); cost.append(c)
        for t,v in bal: eq.append((er.setdefault(t,len(er)),j,v))
        for t in vs: cv.append((cr.setdefault(t,len(cr)),j,-1))
    def legal(p,m): return not(any(p) and (m[0] or m[-1]))
    for p in polebits:
        bits=[0] if any(p) else [0,1]
        for s in bits:
            for j in range(n):
                for a in ([s] if not j else bits):
                    for b in ([s] if j==n-1 else bits):
                        bal=[(('t',j%len(word),p,a,b),-1)]
                        if j: bal.append((('f',p,s,j,a),-1))
                        if j+1<n: bal.append((('f',p,s,j+1,b),1))
                        add(int(not j),bal,[('p',t) for t in range(2) if not j and p[t]])
    opts={}
    for i,tile in enumerate(word):
        for p,m in product(polebits,paths):
            if legal(p,m):
                add(0,[(('t',i,p,m[0],m[-1]),r)]+[(('d',i,t,(p[t],)+m),-1) for t in (0,1)],
                    [('v',i,j) for j in range(5) if m[j]])
        for t,sig in enumerate(tile):
            E=ori[sig]
            h=max(b for a,b,l in E)-6
            for b in {(p[t],)+m for p,m in product(polebits,paths) if legal(p,m)}:
                opts[i,t,b]=[]
                for s in product((0,1),repeat=h):
                    z=b+s
                    if any(l==1 and z[u]*z[v] for u,v,l in E): continue
                    vs=[('h',i,t,j) for j in range(h) if s[j]]
                    ints=[(j,z[u],z[v]) for j,(u,v,l) in enumerate(E) if l>1]
                    add(0,[(('d',i,t,b),1)]+[(('e',i,t,*v),-1) for v in ints],vs)
                    opts[i,t,b].append((vs,ints))
            for j,(u,v,l) in enumerate(E):
                if l>1:
                    for a,b in polebits:
                        for s in inner(l,a,b):
                            add(0,[(('e',i,t,j,a,b),1)],[('s',i,t,j,k) for k,c in enumerate(s) if c])
    def mat(data,k):
        a,b,v=zip(*data)
        return coo_matrix((v,(a,b)),shape=(k,len(cost))).tocsr()
    res=linprog(cost,A_eq=mat(eq,len(er)),b_eq=np.zeros(len(er)),
                A_ub=mat(cv,len(cr)),b_ub=-np.ones(len(cr)),method='highs')
    assert res.success
    F=Fraction
    x=[F(float(v)).limit_denominator(10**7) for v in res.x]
    e=[0]*len(er); c=[0]*len(cr)
    for i,j,a in eq: e[i]+=a*x[j]
    for i,j,a in cv: c[i]+=a*x[j]
    hi=sum(x[j] for j,v in enumerate(cost) if v) if min(x)>=0 and not any(e) and max(c)<=-1 else None
    w={u:F(max(0,float(-res.ineqlin.marginals[j]))).limit_denominator(10**6)/
       (1 if u[0]=='p' else r) for u,j in cr.items()}
    mult=lcm(*(x.denominator for x in w.values()))
    w={u:int(v*mult) for u,v in w.items()}
    g=reduce(gcd,w.values()); w={u:v//g for u,v in w.items()}
    W=sum(v*(1 if u[0]=='p' else r) for u,v in w.items())
    A=0
    for p in polebits:
        mats=[]
        for i,tile in enumerate(word):
            M={}
            for m in paths:
                if not legal(p,m): continue
                val=sum(w['v',i,j] for j in range(5) if m[j])
                for t,sig in enumerate(tile):
                    E=ori[sig]; scores=[]
                    for vs,ints in opts[i,t,(p[t],)+m]:
                        score=sum(w[u] for u in vs)
                        for j,a,b in ints:
                            score+=max(sum(w['s',i,t,j,k] for k,c in enumerate(s) if c)
                                       for s in inner(E[j][2],a,b))
                        scores.append(score)
                    val+=max(scores)
                ab=m[0],m[-1]
                M[ab]=max(M.get(ab,0),val)
            mats.append(M)
        for s in (0,1):
            dp={s:0}
            for M in mats*r:
                nd={}
                for (a,b),v in M.items():
                    if a in dp: nd[b]=max(nd.get(b,0),dp[a]+v)
                dp=nd
            if s in dp: A=max(A,dp[s]+sum(w['p',t] for t in (0,1) if p[t]))
    assert hi is None or F(W,A)<=hi
    return W,A,hi,{k:v for k,v in w.items() if v}
test=[]
for k,S in groups.items():
    for tile in S[:3]: test.append(([tile],3))
if (4,) in groups and (5,) in groups:
    test.append(([groups[(4,)][0],groups[(5,)][0]],2))
for word,r in test:
    W,A,hi,w=price(word,r)
    print("word of signature pairs",word,"repeat",r,"W,A",W,A,"exact bounds",
          str(Fraction(W,A)),str(hi),"2W-5A",2*W-5*A,flush=True)
    if Fraction(W,A)>Fraction(12,5) or word==test[0][0]:
        print("disks (boundary=0..6; pole=0; other labels are hubs)",
              {s:ori[s] for tile in word for s in tile},"weights",w,flush=True)
    if monotonic()-start>275: break
print("seconds",round(monotonic()-start,1))
```
