```python
from functools import lru_cache
from math import gcd, lcm
from collections import Counter
from time import monotonic

# Determine which denominators can actually occur in the entire star of
# a seed. A vertex basis is a square nonsingular submatrix of its tight
# interior rhombus normals. Compute ALL distinct nonzero absolute minors
# of maximal order, then ALL torsion residues supported by such a basis.
start = monotonic()

def grid(n):
    pts = [(i,j) for i in range(n+1) for j in range(i+1)]
    ins = [p for p in pts if 0<p[1]<p[0]<n]
    rh = []
    for u,v in [((1,0),(1,1)),((0,1),(1,1)),((1,0),(0,-1))]:
        for i,j in pts:
            q = ((i,j),(i+u[0],j+u[1]),(i+v[0],j+v[1]),
                 (i+u[0]+v[0],j+u[1]+v[1]))
            if all(0<=b<=a<=n for a,b in q): rh.append(q)
    return ins,rh

def tight(n,b,double):
    ins,rh = grid(n)
    l,m,v = b
    h = dict(zip(ins,double))
    for i in range(n+1):
        h[i,0] = 2*sum(l[:i])
        h[i,i] = 2*sum(v[:i])
    for j in range(n+1):
        h[n,j] = 2*(sum(l)+sum(m[:j]))
    A = []
    for q in rh:
        signs = (-1,1,1,-1)
        s = sum(c*h[p] for p,c in zip(q,signs))
        assert s>=0
        if not s:
            a = tuple(sum(c for p,c in zip(q,signs) if p==k) for k in ins)
            if any(a): A.append(a)
    return A

def canon(A):
    seen = set()
    for r in A:
        k = next((v for v in r if v),0)
        if k:
            seen.add(tuple(-x for x in r) if k<0 else tuple(r))
    return tuple(sorted(seen))

def choices(A,d):
    # Every full-rank subset uses at least one row incident to column j.
    sz = [sum(bool(r[j]) for r in A) for j in range(d)]
    j = min(range(d),key=lambda j:sz[j])
    U = [r for r in A if r[j]]
    U.sort(key=lambda r:(min(abs(x) for x in r if x),sum(map(bool,r)),r))
    others = [r for r in A if not r[j]]
    for i,r in enumerate(U):
        if len(others)+len(U)-i<d: break
        k = min((k for k in range(d) if r[k]),key=lambda k:(abs(r[k]),sz[k],k))
        yield r,k,others+U[i+1:]

def egcd(a,b):
    if b==0: return abs(a),1 if a>0 else -1,0
    g,x,y = egcd(b,a%b)
    return g,y,x-(a//b)*y

def unit_contract(r,k,B):
    assert abs(r[k])==1
    t = r[:k]+r[k+1:]
    return canon([b[:k]+b[k+1:] if not b[k] else
                  tuple(x-r[k]*b[k]*y for x,y in zip(b[:k]+b[k+1:],t))
                  for b in B])

def det_contract(r,k,B):
    if abs(r[k])==1: return 1,unit_contract(r,k,B)
    # Right-multiply by unimodular two-column operations taking r to g*e_k.
    r = list(r)
    B = list(map(list,B))
    for j in range(len(r)):
        if j==k or not r[j]: continue
        a,b = r[k],r[j]
        g,x,y = egcd(a,b)
        assert a*x+b*y==g
        for w in B:
            u,v = w[k],w[j]
            w[k],w[j] = x*u+y*v,(-b//g)*u+(a//g)*v
        r[k],r[j] = g,0
    return abs(r[k]),canon(w[:k]+w[k+1:] for w in B)

def stop():
    if monotonic()>deadline: raise TimeoutError

@lru_cache(maxsize=60000)
def minors(d,A):
    stop()
    if not d: return frozenset([1])
    if len(A)<d: return frozenset()
    if d==1: return frozenset(abs(r[0]) for r in A)
    ans = set()
    for r,k,B in choices(A,d):
        g,C = det_contract(r,k,B)
        ans.update(g*x for x in minors(d-1,C))
    return frozenset(ans)

def fullrank(A,d):
    for k in range(d):
        i = next((i for i,r in enumerate(A) if r[k]),None)
        if i is None: return False
        p = A[i]
        U = []
        for j,r in enumerate(A):
            if j==i: continue
            if r[k]:
                g = gcd(r[k],p[k])
                t = tuple((p[k]//g)*x-(r[k]//g)*y for x,y in zip(r,p))
                g = gcd(*t)
                if g: U.append(tuple(x//g for x in t))
            else: U.append(r)
        A = U
    return True

@lru_cache(maxsize=30000)
def torsion(d,A,D):
    stop()
    if not d: return frozenset([()])
    if len(A)<d: return frozenset()
    if d==1:
        return frozenset((x,) for (a,) in A for x in range(0,D,D//gcd(a,D)))
    ans = set()
    for r,k,B in choices(A,d):
        a = r[k]
        rr = r[:k]+r[k+1:]
        if abs(a)==1: C = unit_contract(r,k,B)
        else:
            def elim(b):
                g = gcd(a,b[k])
                return tuple((a//g)*x-(b[k]//g)*y for x,y in zip(b[:k]+b[k+1:],rr))
            C = canon(elim(b) for b in B)
        g = gcd(a,D)
        e = D//g
        inv = pow(a//g,-1,e) if e>1 else 0
        for v in torsion(d-1,C,D):
            t = -sum(x*y for x,y in zip(rr,v))
            if t%g: continue
            for x in range(((t//g)*inv)%e,D,e):
                w = v[:k]+(x,)+v[k:]
                if w in ans: continue
                if g>1 and not fullrank([r]+[b for b in B if sum(z*y for z,y in zip(b,w))%D==0],d):
                    continue
                ans.add(w)
    return frozenset(ans)

l7 = (9,8,8,3,3,2,0)
t7 = ((10,0,0,0),(2,2,0,0),(0,2,2,0),(5,5,1,1),(0,2,0,0),(1,0,3,0),(4,1,0,3))
cases = []
for n,l,t in [(7,l7,t7),(8,tuple(x+2 for x in l7)+(0,),t7+((2,0,0,0),))]:
    b = (l,tuple(sum(row[j] for row in t)//2 for j in range(4)),
         tuple(x+sum(row)//2 for x,row in zip(l,t)))
    h = [2*sum(l[:i])+sum(sum(row[:j]) for row in t[:i]) for i,j in grid(n)[0]]
    cases.append(("original"+str(n),n,b,h))
cases.extend([
    ("small-six",7,((3,2,2,1,1,0,0),(4,3,2,1),(5,4,4,3,1,1,1)),
     (16,20,24,23,28,31,25,30,33,34,26,31,35,36,36)),
    ("four7",7,((5,5,4,2,2,2,0),(3,3,3,1),(8,6,5,4,3,2,2)),
     (26,34,37,38,44,45,42,48,51,52,46,52,55,56,56)),
    ("four8",8,((4,3,3,1,1,1,0,0),(5,3,3,2),(5,5,5,4,3,2,1,1)),
     (18,24,28,30,34,37,32,38,41,44,34,40,45,48,48,36,42,47,50,50,50))
])

for label,n,b,h in cases:
    A = canon(tight(n,b,h))
    d = len(h)
    deadline = min(start+260,monotonic()+38)
    try: ds = sorted(minors(d,A))
    except TimeoutError:
        print(label,"maximal-minor enumeration unfinished",flush=True)
        continue
    print(label,"distinct nonzero maximal minor magnitudes",ds,"rows",len(A),"dimension",d,flush=True)
    byorder = Counter()
    half = set()
    for D in ds:
        if D==1: continue
        deadline = min(start+260,monotonic()+22)
        try: K = torsion(d,A,D)
        except TimeoutError:
            print(label,"torsion unfinished for",D,flush=True)
            continue
        orders = Counter(D//gcd(D,*w) for w in K)
        byorder.update({k:v for k,v in orders.items() if k==D})
        print("D",D,"order histogram",dict(sorted(orders.items())),flush=True)
        if D==2:
            half = {sum(x<<j for j,x in enumerate(v)) for v in K if any(v)}
            if len(half)<64: print("half residue masks",sorted(half),flush=True)
        if D>2:
            for w in sorted(v for v in K if gcd(D,*v)==1)[:4]:
                assert fullrank([r for r in A if sum(x*y for x,y in zip(r,w))%D==0],d)
                print("order",D,"sample residue numerator",w,flush=True)
    if label=="original7" and half:
        assert half=={544,6504,6984,8480,14408,16896,16928,23368,23400,24576,24864,30792,31080}
    print("seconds cumulative",round(monotonic()-start,2),flush=True)
    minors.cache_clear()
    torsion.cache_clear()
```
