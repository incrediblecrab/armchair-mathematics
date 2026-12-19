```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Independent transfer: Lagrange determinant in x,y,z, then exact basis changes.
L,R,D = 6,20,18
states = [(a,b,c) for a in range(L+1) for b in range(L-a+1) for c in range(L-a-b+1)]
ix = {v:i for i,v in enumerate(states)}
mono = [(k,h,j) for k in range(L+1) for h in range(L-k+1) for j in range(2*h+1)]
im = {v:i for i,v in enumerate(mono)}
left = np.zeros((len(states),len(mono)),dtype=object)
for i,(a,b,c) in enumerate(states):
    for k in range(a+1):
        for j in range(b+1):
            left[i,im[k,b+c,2*j+c]] = (-1)**(a-k)*comb(a,k)*comb(b,j)

@cache
def col(v,h):
    return comb(v+h,h), (comb(v+h-1,h-1) if h else 0)

def entry(src,dst,r):
    delta = [a+r-b for a,b in zip(src,dst)]
    if any(h<0 or h%2 for h in delta):
        return 0
    (a,x),(b,y),(c,z) = [col(v,h//2) for v,h in zip(dst,delta)]
    return a*b*c-a*y*z-b*x*z-c*x*y-2*x*y*z

def make(r):
    raw = np.zeros((len(mono),len(states)),dtype=object)
    for i,(k,h,j) in enumerate(mono):
        src = (k,j,2*h-j)
        for H in range(L+1):
            K = k+2*h+r-2*H
            if K<0:
                continue
            for J in range(H+1):
                m = entry(src,(K,J,2*H-J),r)
                if m:
                    for a in range(min(L-H,K)+1):
                        raw[i,ix[a,H-J,J]] = comb(K,a)*m
    v = left@raw
    for a in range(L+1):
        for H in range(L-a+1):
            for J in range(H+1):
                for t in range(J%2,J,2):
                    v[:,ix[a,H-J,J]] -= comb(H-t,(J-t)//2)*v[:,ix[a,H-t,t]]
    assert np.min(v)>=0
    return v

M = [make(r) for r in range(R+2+2*(D+1))]
assert np.array_equal(M[0],np.eye(len(states),dtype=int))
init = M[0][ix[0,0,0]]+M[0][ix[1,0,0]]
example = init@M[2]@M[2]
assert [example[ix[v]] for v in [(0,2,0),(0,0,2),(0,1,0)]] == [1,8,3]

def sgn(z):
    return int(z>0)-int(z<0)

def rad(a,b,d):
    x,y=sgn(a),sgn(b) if d else 0
    if not x or not y or x==y:
        return x or y
    return x*sgn(a*a-b*b*d)

def cmp(u,v):
    # Compare (p+s sqrt(d))/q to (P+S sqrt(E))/Q.
    p,s,d,q=u
    P,S,E,Q=v
    a,b,c=p*Q-P*q,s*Q,-S*q
    x,y=rad(a,b,d),sgn(c) if E else 0
    if not x or not y or x==y:
        return x or y
    return x*rad(a*a+b*b*d-c*c*E,2*a*b,d)

def rational(f):
    return (f.numerator,0,0,f.denominator)

def interval(V):
    lo,hi=(0,0,0,1),None
    for a,b,c in V:
        if not (a or b or c):
            continue
        if not b:
            return None
        if c:
            d=b*b-4*a*c
            if d<0:
                return None
            l,u=(b,-1,d,2*c),(b,1,d,2*c)
            if hi is None or cmp(u,hi)<0:
                hi=u
        else:
            l=(a,0,0,b)
        if cmp(l,lo)>0:
            lo=l
        if hi is not None and (cmp(lo,hi)>0 or cmp(hi,(0,0,0,1))<=0):
            return None
    return lo,hi

menu = list(dict.fromkeys([Fraction(1,3)] +
           [Fraction(1,k) for k in range(2,25)] +
           sorted({Fraction(j,k) for k in range(2,33) for j in range(1,k)})))

for e in (0,1):
    ids=[[i for i,(a,b,c) in enumerate(states) if a+b+c<=5+e and c%2==p]
         for p in (0,1)]
    block={(p,r):M[r][np.ix_(ids[p^(r%2)],ids[p])]
           for p in (0,1) for r in range(1,len(M))}
    newton={}
    for p in (0,1):
        for r in (R,R+1):
            u=np.array([block[p,r+2*j] for j in range(D+2)],dtype=object)
            dif=[]
            for j in range(D+1):
                dif.append(u[0][np.any(u[0]!=0,axis=1)])
                u=np.diff(u,axis=0)
            assert not np.any(u)
            v=np.concatenate(dif)
            assert np.min(v)>=0
            newton[p,r]=v
    Y=np.array([[int(states[i]==(0,5-2*j,e+2*j)) for j in range(3)] for i in ids[e]],dtype=object)
    root=[ids[0].index(ix[a,0,0]) for a in (0,1)]
    common=set(Fraction(1,k) for k in range(2,25))
    used=Counter()
    by_bad_size=Counter()
    direct=Counter()
    samples={}
    margins={}
    exceptions=[]
    def certify(V,family):
        U=V[np.any(V!=0,axis=1)]
        assert len(U)
        A,B,C=U.T
        def worst(z):
            j,k=z.numerator,z.denominator
            return max(k*k*A-j*k*B+j*j*C)
        z=Fraction(1,3)
        score=worst(z)
        if score>=0:
            iv=interval(U)
            if iv is None:
                return False
            lo,hi=iv
            for v in menu:
                if cmp(rational(v),lo)>0 and (hi is None or cmp(rational(v),hi)<0):
                    z=v
                    break
            else:
                if hi is not None and cmp(lo,hi)==0:
                    exceptions.append(("singleton",lo))
                    used[family,"singleton"]+=1
                    return True
                for d in range(6,160):
                    scale=2**d
                    a,b=0,scale
                    while cmp((b,0,0,scale),lo)<=0:
                        b*=2
                    while b-a>1:
                        mid=(a+b)//2
                        if cmp((mid,0,0,scale),lo)<=0: a=mid
                        else: b=mid
                    z=Fraction(b,scale)
                    if hi is None or cmp(rational(z),hi)<0:
                        break
                else:
                    raise ArithmeticError(iv)
            score=worst(z)
        assert score<0
        used[family,str(z)]+=1
        margins[family,str(z)]=max(margins.get((family,str(z)),score),score)
        for v in tuple(common):
            if worst(v)>=0:
                common.remove(v)
        return True
    todo=[((),e,Y)]
    while todo:
        tail,p,T=todo.pop()
        by_bad_size[sum(tail)]+=1
        if sum(tail)>=10+e and p==0:
            a,b,c=T[root].sum(axis=0)
            delta=b*b-4*a*c
            assert min(a,c,delta)>0
            direct[sum(tail)]+=1
            if "least" not in samples or samples["least"][0]>delta:
                samples["least"]=(delta,tail,(a,b,c))
        for r in (R,R+1):
            assert certify(newton[p,r]@T,"family"), (r,tail)
        for r in range(1,R):
            V=block[p,r]@T
            if not certify(V,"finite"):
                assert sum(tail)+r<=15,(r,tail)
                todo.append(((r,)+tail,p^(r%2),V))
    # Positivity of the one-block A and C, also at the base points of both parity families.
    one=[]
    for n in range(10+e,R+2,2):
        a,b,c=(init@M[n])[[ix[0,5-2*j,2*j+e] for j in range(3)]]
        assert min(a,c,b*b-4*a*c)>0
        one.append((n,a,c))
    print("parity",e,"bad-tail sizes",sorted(by_bad_size.items()),
          "direct exceptions",dict(direct),samples,flush=True)
    print("strict witnesses (z=-w): branch count and worst integer numerator",
          sorted((f,z,n,margins.get((f,z))) for (f,z),n in used.items()),
          "common reciprocals",sorted(map(str,common)),"touch-only",exceptions[:3],flush=True)
    print("one-block (N,A,C)",one,flush=True)
```
