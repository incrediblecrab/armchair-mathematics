```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd, lcm, comb
import numpy as np
from scipy.optimize import linprog

n = 7
b = np.array([[5,3,3,1,0,0,0],[5,3,2,1,0,0,0],[9,4,4,3,3,0,0]])
def indices(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def bits(flags):
    return sum(1 << i for i,t in enumerate(flags) if t)

def arrays(B, cap=4):
    L,U,V = B.tolist()
    cells = [(i,c) for i in range(n) for c in range(V[i],L[i],-1)]
    pos = {p:k for k,p in enumerate(cells)}
    m = len(cells)
    last = max(i for i in range(n) if U[i])
    top = [pos.get((i-1,c),m) for i,c in cells]
    right = [pos.get((i,c+1),m+1) for i,c in cells]
    hi = [min(i,last-sum(V[r]>=c for r in range(i+1,n))) for i,c in cells]
    word = [0]*m+[-1,last]
    used = [0]*n
    out = []
    def visit(k):
        if k == m:
            X = np.zeros((n,n),dtype=int)
            for (i,c),j in zip(cells,word):
                X[i,j] += 1
            out.append(X)
            return
        for j in range(word[top[k]]+1,min(word[right[k]],hi[k])+1):
            if used[j] == U[j] or (j and used[j] == used[j-1]):
                continue
            word[k] = j
            used[j] += 1
            visit(k+1)
            used[j] -= 1
            if len(out)>=cap:
                return
    visit(0)
    return out

def slacks(X,L):
    H,V = X.cumsum(axis=1),X.cumsum(axis=0)
    out = []
    for i in range(n):
        for j in range(i+1):
            out.append(X[i,j])
            if i:
                out.append(L[i-1]-L[i]+(H[i-1,j-1] if j else 0)-H[i,j])
            if j:
                out.append(V[i-1,j-1]-V[i-1,j]-X[i,j])
    return np.array(out)

free = [(i,j) for i in range(1,n-1) for j in range(i)]
f = len(free)
D = np.zeros((n,n,f),dtype=int)
for k,(i,j) in enumerate(free):
    D[i,j,k] = D[-1,i,k] = 1
    D[i,i,k] = D[-1,j,k] = -1
N = slacks(D,np.zeros(n,dtype=int))
seed = np.array(arrays(b))
assert len(seed)==3
Q = np.array([slacks(X,b[0]) for X in seed])
assert Q.min()>=0
Z = np.array([[X[i,j] for i,j in free] for X in seed])
v,w = Z[1]-Z[0],Z[2]-Z[0]
minors = [(int(v[i]*w[j]-w[i]*v[j]),i,j) for i,j in combinations(range(f),2)]
assert gcd(*(d for d,i,j in minors))==1
common = bits((Q==0).all(axis=0) & (N!=0).any(axis=1))
edge = [bits((Q[k]>0)&(Q[(k+1)%3]==0)&(Q[(k+2)%3]==0)) for k in range(3)]
full = (1<<len(N))-1
names, G, Xg, masks = [], [], [], []
t = np.arange(n)
for p in range(1,8):
    for q in range(1,8):
        for j in range(max(0,p+q-7),min(p,q)+1):
            g = np.array([1*(t<p),1*(t<q),1*(t<j)+1*(t<p+q-j)])
            x = np.zeros((n,n),dtype=int)
            for k in range(q):
                x[k if k<j else p+k-j,k]=1
            s = slacks(x,g[0])
            assert min(s)>=0 and (x.sum(0)==g[1]).all() and (x.sum(1)==g[2]-g[0]).all()
            names.append(f"{p}{q}{j}")
            G.append(g)
            Xg.append(x)
            masks.append(bits(s==0))

def describe(S):
    return " ".join(names[h] for h in indices(S))
def boundary(S):
    return b+sum(G[h] for h in indices(S))
def rank101(A):
    B = A.copy()%101
    r = 0
    for j in range(f):
        p = next((i for i in range(r,len(B)) if B[i,j]),None)
        if p is None:
            continue
        B[[r,p]] = B[[p,r]]
        B[r] = (B[r]*pow(int(B[r,j]),-1,101))%101
        B[r+1:] = (B[r+1:]-B[r+1:,j:j+1]*B[r])%101
        r += 1
    return r
@lru_cache(None)
def relation(m):
    ids = list(indices(m))
    A = N[ids]
    if rank101(A)<f-2:
        from sympy import Matrix
        if Matrix(A).rank()<f-2:
            return None
    assert not (A@v).any() and not (A@w).any()
    r = linprog(np.ones(len(ids)),A_eq=A.T,b_eq=-A.sum(0),method="highs-ds")
    if not r.success:
        return None
    z = [1+Fraction(float(h)).limit_denominator(10**6) for h in r.x]
    den = lcm(*(h.denominator for h in z))
    u = [int(h*den) for h in z]
    div = gcd(*u)
    u = [h//div for h in u]
    assert min(u)>0 and not (np.array(u,dtype=object)@A).any()
    return tuple(u)
@lru_cache(None)
def certificate(S):
    m = full
    for h in indices(S):
        m &= masks[h]
    if not all(e&m for e in edge):
        return None
    u = relation(common&m)
    if u is None:
        return None
    return (common&m,u,tuple(next(indices(e&m)) for e in edge))

def print_escape(S,found):
    B = boundary(S)
    x = seed[0]+sum(Xg[h] for h in indices(S))
    assert {a.tobytes() for a in found}=={a.tobytes() for a in seed+x-seed[0]}
    s = slacks(x,B[0])
    det,i,j = next(z for z in minors if z[0])
    a = np.zeros(f,dtype=int)
    c = a.copy()
    a[i],a[j],c[i],c[j] = w[j],-w[i],-v[j],v[i]
    if det<0:
        det,a,c = -det,-a,-c
    eq = det*np.eye(f,dtype=int)-np.outer(v,a)-np.outer(w,c)
    tests = [(z,0) for h in eq if h.any() for z in (h,-h)]
    tests += [(-a,0),(-c,0),(a+c,det)]
    for h,ub in tests:
        r = linprog(-h,A_ub=-N,b_ub=s,bounds=(None,None),method="highs-ds")
        assert r.success
        if -r.fun<=ub+1e-8:
            continue
        z = [Fraction(float(t)).limit_denominator(10**6) for t in r.x]
        den = lcm(*(t.denominator for t in z))
        dz = np.array([int(t*den) for t in z],dtype=object)
        assert min(s*den+N@dz)>=0 and h@dz>den*ub
        print("ESCAPE",describe(S),"boundary",B.tolist(),"base arrays",[a.tolist() for a in found],
              "D",den,"extra integral array",(den*x+D@dz).tolist(),"H(D)>=",comb(den+2,2)+1)
        return
    raise AssertionError("Inconclusive fast certificate without a separating witness")

def maximal(sets):
    acc = []
    for s in sorted(set(sets),key=int.bit_count,reverse=True):
        if not any((s & t)==s for t in acc):
            acc.append(s)
    return acc
def forbid(faces,B):
    return maximal(t for s in faces for t in
                   ([s] if (s&B)!=B else [s^(1<<h) for h in indices(B)]))

def run():
    keep = 0
    for h in range(len(G)):
        k = len(arrays(b+G[h]))
        assert 3<=k<=4
        if k==3:
            keep |= 1<<h
    print("Individually base-three (p,q,j concatenated):",describe(keep),flush=True)
    faces = [keep]
    forbidden = []
    for i,j in combinations(indices(keep),2):
        k = len(arrays(b+G[i]+G[j]))
        assert 3<=k<=4
        if k==4:
            B = (1<<i)|(1<<j)
            forbidden.append(B)
            faces = forbid(faces,B)
    print("Forbidden pairs:",[describe(B) for B in forbidden],"initial maximal sets:",len(faces),flush=True)

    # A maximal set certified by shared tight inequalities simultaneously
    # certifies every subset, with arbitrary positive integer coefficients.
    while True:
        S = next((s for s in faces if certificate(s) is None),None)
        if S is None:
            break
        for h in list(indices(S)):
            if certificate(S^(1<<h)) is None:
                S ^= 1<<h
        found = arrays(boundary(S))
        assert len(found)>=3
        if len(found)==3:
            print_escape(S,found)
            return
        forbidden.append(S)
        faces = forbid(faces,S)
        print("New minimal fourth:",describe(S),"maximal sets now",len(faces),flush=True)

    print("ALL SUPPORT SIZES CLASSIFIED. Minimal obstructions within the 30:",[describe(B) for B in forbidden])
    for s in faces:
        am,u,es = certificate(s)
        print("maximal triangle: omit",describe(keep^s),"size",s.bit_count(),"active normal rows",list(indices(am)),
              "positive integer relation",u,"edge rows opposite seed vertices",es)
    # Inclusion-exclusion for the union of the powersets of maximal faces.
    coeff = Counter()
    for s in faces:
        delta = Counter({s:1})
        for t,k in coeff.items():
            delta[t&s] -= k
        coeff.update(delta)
        coeff = Counter({t:k for t,k in coeff.items() if k})
    cnt = [sum(k*comb(t.bit_count(),j) for t,k in coeff.items() if t.bit_count()>=j)
           for j in range(keep.bit_count()+1)]
    print("Counts of base-three supports by size starting at 0:",cnt)
    print("Total base-three supports including empty:",sum(cnt),"out of",2**len(G))
    assert cnt[:4]==[1,30,429,3898]

run()
```
