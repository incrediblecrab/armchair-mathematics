```python
from itertools import combinations
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def matrix(g,S):
    return tuple(tuple(int(j in g[i])-int(j!=i and j not in g[i] and
        any(j in g[k] for k in g[i] if k in S)) for j in S) for i in S)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def mv(A,x):
    return tuple(dot(row,x) for row in A)

def vm(y,A):
    return tuple(dot(y,col) for col in zip(*A))

def exact(x):
    z=[Fraction(float(u)).limit_denominator(100000) for u in x]
    h=lcm(*(u.denominator for u in z))
    p=tuple(int(u*h) for u in z)
    f=gcd(*p)
    return tuple(u//f for u in p) if f else p

def alternative(A):
    m,n=len(A),len(A[0])
    lp=linprog(np.ones(n),A_ub=-np.array(A),b_ub=-np.ones(m),bounds=(0,None),method="highs")
    if lp.success:
        z=exact(lp.x)
        assert min(z)>=0 and min(mv(A,z))>0
        return True,z
    assert lp.status==2
    lp=linprog(np.ones(m),A_ub=np.array(A).T,b_ub=np.zeros(n),
               A_eq=[np.ones(m)],b_eq=[1],bounds=(0,None),method="highs")
    assert lp.success
    y=exact(lp.x)
    assert min(y)>=0 and max(y)>0 and max(vm(y,A))<=0
    return False,y

def strong(g):
    for i in range(len(g)):
        s={i}
        while True:
            t=s.union(*(g[j] for j in s))
            if t==s: break
            s=t
        if len(s)!=len(g): return False
    return True

def losses(g,S,a):
    T=tuple(i for i in S if i!=a)
    A,B=matrix(g,S),matrix(g,T)
    return [(i,j) for k,i in enumerate(T) for l,j in enumerate(T)
            if B[k][l]>A[S.index(i)][S.index(j)]]

# U = disjoint union of a cycle C and a path t1,...,tk; the path
# closes via v. All path vertices initially point to d, and d -> v.
# C has two consecutive arcs into v and almost independent arcs into d.
def graph(m,k):
    d,v=m+k,m+k+1
    P={0,1}
    D={2,3}|set(range(5,m-1,2))
    g=[{(i+1)%m}|({v} if i in P else set())|({d} if i in D else set()) for i in range(m)]
    g += [{(j+1 if j<d-1 else v),d} for j in range(m,d)]
    return g+[{v},{m}]

def check(g,m,k):
    d,v=m+k,m+k+1
    V=tuple(range(v+1))
    U=V[:-2]
    T,S=U+(d,),U+(v,)
    N,M=matrix(g,U),matrix(g,V)
    common=tuple(int(i<m) for i in U)
    assert max(vm(common,N))<=0
    y=common+(0,0)
    r=vm(y,M)
    a,b=r[d],r[v]
    if a<=0 or b>=0: return
    price=(-b,a)
    cases=[]
    for W,h in ((S,v),(T,d)):
        A=matrix(g,W)
        yes,x=alternative(A[:-1])
        if not yes: return
        assert x[-1]>0
        q=tuple(price[0]*M[i][d]+price[1]*M[i][v] for i in W)
        augmented=tuple(row+(c,) for row,c in zip(A,q))
        yes,w=alternative(augmented)
        if not yes: return
        assert w[-1]>0
        cases.append((W,A,x,w))
    # At the boundary price neither single-deletion pool glues, but
    # the common ray has price zero. Test the enlarged pool exactly,
    # for now using only this one common ray rather than the whole cone.
    # Variables are y_S,y_T,c. All local dual and full head inequalities
    # are homogeneous, with c >= 1 if including the common ray rescues.
    W1,A1,_,_=cases[0]
    W2,A2,_,_=cases[1]
    n=len(W1)
    constraints=[tuple(col)+(0,)*(n+1) for col in zip(*A1)]
    constraints += [(0,)*n+tuple(col)+(0,) for col in zip(*A2)]
    constraints += [tuple(M[i][j] for i in W1+W2)+(r[j],) for j in (d,v)]
    lp=linprog(np.ones(2*n+1),A_ub=constraints,b_ub=np.zeros(len(constraints)),
               bounds=[(0,None)]*(2*n)+[(1,None)],method="highs")
    if lp.success:
        z=exact(lp.x)
        assert min(z)>=0 and z[-1]>0 and max(mv(constraints,z))<=0
        Y=[z[-1]*t for t in y]
        for W,vec in ((W1,z[:n]),(W2,z[n:2*n])):
            for i,t in zip(W,vec): Y[i]+=t
        assert max(vm(Y,M))<=0
        kind="rescues"
        cert=(z,tuple(Y),vm(Y,M))
    else:
        assert lp.status==2
        # Find a strict price on the *augmented* pool; keep only exact certificates.
        # With s = price_d / price_v, s must be strictly larger than -b/a.
        # Local test N w + c_d * price_d + c_v * price_v >= 1.
        A=[]
        for side,(W,L,_,_) in enumerate(cases):
            for i,row in zip(W,L):
                A.append(((0,)*n if side else ())+row+(() if side else (0,)*n)+(M[i][d],M[i][v]))
        A.append((0,)*(2*n)+(a,b))
        ok,cert=alternative(tuple(A))
        assert ok
        kind="tightens"
    return kind, dict(heads=(d,v),cycle=m,full_common=r,
        deletion_separators=[x for _,_,x,_ in cases],boundary_price=price,
        augmented_separators=[w for _,_,_,w in cases],after=cert,
        losses=(losses(g,V,d),losses(g,S,v),losses(g,V,v),losses(g,T,d)))

counts=Counter()
stored={}
for m,k in ((9,4),(9,5),(11,4),(11,6),(13,5)):
    d,v=m+k,m+k+1
    base=graph(m,k)
    # Single return arc makes the example strong. Try also changing some
    # path-to-d arcs to d-to-path, creating negative off-head residuals.
    for ret in [None]+[(i,j) for i in range(m,v+1) for j in range(m) if i not in base[j]]:
        for flips in [()]+[(i,) for i in range(m,d)]+list(combinations(range(m,d),2)):
            g=[set(a) for a in base]
            for i in flips:
                g[i].remove(d)
                g[d].add(i)
            if ret:
                i,j=ret
                g[i].add(j)
            assert all(i!=j and i not in g[j] for i in range(len(g)) for j in g[i])
            ans=check(g,m,k)
            if ans is None: continue
            kind,info=ans
            key=(strong(g),kind)
            counts[key]+=1
            if key not in stored:
                stored[key]=dict(out=[sorted(a) for a in g],**info)
        if (True,"rescues") in stored: break
    if (True,"rescues") in stored: break
print(dict(counts))
for key,info in stored.items():
    print(key,info)
```
