```python
from functools import cache
from math import comb, gcd
from collections import Counter

@cache
def gb(n,k,q):
    if not 0 <= k <= n: return 0
    if k == 0 or k == n: return 1
    return gb(n-1,k-1,q) + q**k*gb(n-1,k,q)

@cache
def eligible(k,j,L,Q):
    if L > min(k,j): return 0
    if L == 0: return comb((Q**k-1)//(Q-1),j)
    return eligible(k,j,L-1,Q)-gb(k,L-1,Q)*eligible(L-1,j,L-1,Q)

def add(row,p,c):
    for i,v in enumerate(p): row[i] += c*v

def fold(rows,r,aug):
    n=r+int(aug)
    p=[0]*(n+1)
    for m in range(r):
        h=r-m
        for i,c in enumerate(rows[m]):
            v=c if h&1 else -c
            p[i]+=v
            p[i+h+int(aug)]-=v
    for i in range(1,n): p[i]+=p[i-1]
    return tuple(p[:n])

@cache
def open_aug(f,j,q):
    if f+j==0: return (1,)
    rows=[[0]*(m+1) for m in range(f+j)]
    for i in range(f+1):
        for v in range(j+1):
            if (i,v)!=(f,j):
                add(rows[i+v],open_aug(i,v,q),gb(f,i,q)*comb(j,v))
    return fold(rows,f+j,True)

def polynomials(a,q,Q):
    closed=[]
    for b in range(11):
        n=a+b
        rows=[[0]*(m+1) for m in range(n)]
        for f in range(a):
            for j in range(n-f):
                c=gb(a,f,q)*eligible(b,j,max(0,j-a+f+1),Q)
                if c: add(rows[f+j],open_aug(f,j,q),c)
        for k,p in enumerate(closed): add(rows[a+k],p,gb(b,k,Q))
        closed.append(fold(rows,n,True))
        for r in range(a+2,n+1): yield b,r,fold(rows,r,False)

def gamma(H):
    R=len(H)-1
    assert H==H[::-1]
    g=[]
    for k in range(R//2+1):
        g.append(H[k]-sum(c*comb(R-2*j,k-j) for j,c in enumerate(g)))
    return tuple(g)

def primitive(p):
    while p and not p[-1]: p.pop()
    d=gcd(*p)
    return [v//d for v in p] if d else []

def changes(seq):
    seq=[x>0 for x in seq if x]
    return sum(a!=b for a,b in zip(seq,seq[1:]))

def sturm(p):
    A=primitive(list(p))
    B=primitive([i*p[i] for i in range(1,len(p))])
    C=[A]
    while B:
        C.append(B)
        rem=A
        while len(rem)>=len(B):
            shift=len(rem)-len(B)
            lc=B[-1]
            c=rem[-1] if lc>0 else -rem[-1]
            rem=[abs(lc)*v for v in rem]
            for j,v in enumerate(B): rem[shift+j]-=c*v
            rem=primitive(rem)
        A,B=B,[-v for v in rem]
    return (len(p)-len(C[-1]),changes([(-1)**(len(s)-1)*s[-1] for s in C]),
            changes([s[0] for s in C]),changes([s[-1] for s in C]))

def kernel(a,b,r,q,Q):
    # Z[t,s] counts flats of lower type s in one flat of upper type t;
    # the row operator for mu is Z^{-1}. No use of D^{-1}A here.
    def open_count(k,f,j):
        return gb(a,f,q)*eligible(k,j,max(0,j-a+f+1),Q)
    nodes=[(f+j,'o',f,j) for f in range(a) for j in range(r-f) if open_count(b,f,j)]
    nodes += [(a+k,'c',k,0) for k in range(r-a)]
    nodes=sorted(nodes)+[(r,'t',b,0)]
    Z=[]; M=[]; H=[]
    for it,(rt,kind,k,l) in enumerate(nodes):
        z=[]
        for rs,sk,i,j in nodes[:it]:
            if kind=='o':
                c=gb(k,i,q)*comb(l,j) if sk=='o' else 0
            elif sk=='o':
                c=open_count(k,i,j)
            else:
                c=gb(k,i,Q)
            z.append(c)
        Z.append(z+[1])
        mu=[0]*it
        for w,c in enumerate(z):
            if c: add(mu,M[w],-c)
        M.append(mu+[1])
        if not it:
            H.append((1,))
            continue
        result=[0]*rt
        for s,(rs,*_) in enumerate(nodes[:it]):
            if not z[s]: continue
            h=rt-rs
            coeff=[0]*(h+1)
            for w in range(s,it+1):
                c=Z[it][w]*M[w][s]
                if c: coeff[nodes[w][0]-rs]+=(-1)**h*c
            assert sum(coeff)==0
            v=0
            for j in range(h):
                v-=coeff[j]
                for i,u in enumerate(H[s]): result[i+j]+=v*u
        H.append(tuple(result))
    counts=[0]*(r+1)
    for (rs,*_),c in zip(nodes,Z[-1]): counts[rs]+=c
    assert H[-1][0]==(-1)**r*M[-1][0]
    return H[-1],counts

for params in [(3,5,7,2,4),(8,2,10,3,3),(10,2,12,5,125)]:
    a,b,r,q,Q=params
    H,counts=kernel(*params)
    assert H==next(H0 for b0,r0,H0 in polynomials(a,q,Q) if (b0,r0)==(b,r))
    print("defining kernel",params,"Sturm (square-free degree,V(-inf),V(0),V(+inf))",
          sturm(H),"flat counts",counts if r==7 else "matched rank sum",
          "H",H if r==7 else "agrees with folded recursion",flush=True)

for t in (3,5,7):
    results=Counter()
    for u,v in ((1,1),(1,2),(2,1),(1,3),(3,1)):
        for a in range(2,11):
            for b,r,H in polynomials(a,t**u,t**v):
                G=gamma(H)
                d=(r-1)//2
                test=sturm(G)
                if min(G)<=0 or test!=(d,d,0,0):
                    print("inspect",t,u,v,a,b,r,H,G,test,sturm(H),flush=True)
                    raise SystemExit
                results[(u,v)]+=1
    print("finite gap base",t,"exact full-degree simple negative G counts",dict(results),flush=True)
```
