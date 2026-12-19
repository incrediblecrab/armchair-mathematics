```python
from collections import Counter
from functools import cache
from math import gcd
import sympy as sp

t = sp.Symbol("t")

@cache
def one(s,H):
    a,b,c = s
    out = Counter()
    for i,j,k,m in ((a-1,b+1,c+1,a), (a,b-1,c+1,b), (a+1,b-1,c+1,b),
                    (a,b+1,c-1,c), (a+1,b+1,c-1,c), (a,b+1,c,1)):
        if m and 2*i+j+k <= H:
            out[i,j,k] += m
    return tuple(out.items())

@cache
def move(s,r,H):
    if r==1:
        return one(s,H)
    a,b,c=s
    out=Counter()
    for u,m in one(s,H):
        for v,h in one(u,H):
            out[v]+=m*h
    for i,j,k,m in (
        (a-1,b+2,c,a),(a,b+2,c,a),(a-1,b,c+2,a),(a,b,c+2,a),
        (a,b,c,b+c),(a+1,b,c,2*(b+c)),(a+2,b,c,b+c),
        (a,b,c+2,b),(a,b+2,c,c),(a,b,c+1,1),(a+1,b,c+1,1),(a,b+2,c,1)
    ):
        if m and 2*i+j+k<=H:
            out[i,j,k]+=m
    assert all(v%2==0 for v in out.values())
    return tuple((u,v//2) for u,v in out.items())

def bez(f,g):
    a,b,c=f[:3]
    x,y,z=g[:3]
    A,B,C=b*x-a*y,c*x-a*z,c*y-b*z
    if len(f)==3:
        return A,B,C
    d,w=f[3],g[3]
    D=d*x-a*w
    return A,B,D,C+D,d*y-b*w,d*z-c*w

def inertia(B):
    # -1: indefinite or has a negative eigenvalue; 0: singular PSD; 1: PD.
    if len(B)==3:
        a,b,c=B
        D=a*c-b*b
        if min(a,c,D)<0: return -1
        return int(D>0)
    a,b,c,d,e,f=B
    if min(a,d,f)<0: return -1
    h=a*d-b*b
    if h<0 or a*f<c*c or d*f<e*e: return -1
    D=h*f+2*b*c*e-a*e*e-d*c*c
    if D<0: return -1
    return int(D>0)

@cache
def sturm(c):
    p=sp.Poly.from_list(c[::-1],t,domain=sp.QQ)
    nr=0
    for h,m in p.sqf_list()[1]:
        seq=h.sturm()
        pos=[1 if q.LC()>0 else -1 for q in seq]
        neg=[v*(-1)**q.degree() for v,q in zip(pos,seq)]
        var=lambda s:sum(a!=b for a,b in zip(s,s[1:]))
        nr+=m*(var(neg)-var(pos))
    return nr,p.degree()

def search(d,e,cap):
    H=2*d+2*e
    S=[(a,b,c) for a in range(H//2+1)
       for b in range(H-2*a+1) for c in range(H-2*a-b+1)]
    idx={s:j for j,s in enumerate(S)}
    maps={r:[tuple((idx[u],m) for u,m in move(s,r,H)) for s in S] for r in (1,2)}
    ids=[[j for j,s in enumerate(S) if s[1]%2==ep] for ep in (0,1)]
    anchor=[idx[0,0,1],idx[0,1,0]]
    width=2*(d+1)
    zero=(0,)*width
    A=[]
    for a,b,c in S:
        v=list(zero)
        if a==0 and b%2==e and b//2<=d:
            if b+c==H: v[b//2]=1
            if b+c==H-1: v[d+1+b//2]=1
        A.append(tuple(v))

    def prepend(A,r):
        out=[]
        for targets in maps[r]:
            v=list(zero)
            for u,m in targets:
                if A[u]!=zero:
                    for j,q in enumerate(A[u]):
                        v[j]+=m*q
            out.append(tuple(v))
        return out

    tally=Counter()
    checks=Counter()
    first_unresolved=[]
    def certify(A,ep):
        u=A[anchor[ep]]
        if inertia(bez(u[:d+1],u[d+1:]))!=1:
            return False
        pairs=[]
        for j in ids[ep]:
            v=A[j]
            if v!=zero:
                h=gcd(*v)
                f=tuple(x//h for x in v[:d+1])
                g=tuple(x//h for x in v[d+1:])
                pairs.append((f,g))
        pairs=list(dict.fromkeys(pairs))
        for j,(f,g) in enumerate(pairs):
            checks["diagonal"]+=1
            if inertia(bez(f,g))<0:
                return False
            for h,k in pairs[:j]:
                B=tuple(x+y for x,y in zip(bez(f,k),bez(h,g)))
                checks["mixed"]+=1
                if inertia(B)<0:
                    return False
        return True

    def visit(A,w,L):
        ep=(e-L)%2
        # The empty prefix has no positive anchor: handle this exact word
        # separately at every visited suffix having the chosen final parity.
        if ep==0 and L//2>=d:
            v=A[idx[0,0,0]]
            f,g=v[:d+1],v[d+1:]
            total=tuple(x+y for x,y in zip(f,g))
            if any(total):
                primitive=tuple(x//gcd(*total) for x in total)
                nr,deg=sturm(primitive)
                assert nr==deg,("FULL COUNTEREXAMPLE",w,L//2-d,f,g,nr,deg)
                checks["direct full slices"]+=1
                checks["direct full real zeros"]+=nr
            if any(f) and any(g):
                assert inertia(bez(f,g))==1,("pair not PD",w,L//2-d,f,g)
                checks["direct strict pairs"]+=1

        if certify(A,ep):
            tally[L,"certified"]+=1
            return
        tally[L,"expand"]+=1
        if L>=cap:
            tally[L,"unresolved"]+=1
            if len(first_unresolved)<3:
                first_unresolved.append(w)
            return
        for r in (1,2):
            visit(prepend(A,r),(r,)+w,L+r)

    visit(A,(),0)
    print("d, final parity:",d,e,"weight bound",H,"states",len(S),flush=True)
    print("size: (#expanded, #certified, #unresolved)",
          [(L,tally[L,"expand"],tally[L,"certified"],tally[L,"unresolved"])
           for L in sorted({L for L,_ in tally})],flush=True)
    print("checks:",dict(checks),"first unresolved:",first_unresolved,flush=True)
    print("unbounded-length coverage:",not first_unresolved,flush=True)

for d,e,cap in ((2,0,16),(2,1,17),(3,0,18),(3,1,19)):
    search(d,e,cap)
```
