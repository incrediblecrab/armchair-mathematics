```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import sympy as sp

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:
        return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def gamma(d,h,off,q,m):
    N=q+off
    top=(d,0)
    geom=[(u,j) for u in range(d) for j in range(min(m,d-1-u)+1)]+[top]
    states=sorted((u+j+b,(u,j),b) for u,j in geom for b in range(h+1))
    # For a fixed upper flat of each type, enumerate its lower-flat populations.
    lower={}
    for B in geom:
        v,k=B
        for A in geom:
            u,j=A
            if B==top:
                lower[A,B]=1 if A==top else gauss(d,u,q)*comb(m,j)
            elif u<=v and j<=k:
                lower[A,B]=gauss(v,u,q)*comb(k,j)
            else:
                lower[A,B]=0
    uni={(t,b):(1 if t==b else comb(N if b==h else b,t))
         for b in range(h+1) for t in range(b+1)}
    seen=[]
    for r,B,b in states:
        # Proposition 4.6, last-step recursion on lower intervals.
        f=[int(r==0)]+[0]*r
        for a,A,t,p in seen:
            if a>=r or t>b:
                continue
            w=lower[A,B]*uni[t,b]
            if not w:
                continue
            gap=r-a
            if gap%2==0:
                w=-w
            for i,c in enumerate(p):
                v=w*c
                for j in range(i,i+gap+1):
                    f[j]+=v
        assert f==f[::-1]
        seen.append((r,B,b,f))
    # Proposition 4.7: H* = F* · (zeta^rev)^sgn.
    R=d+h
    H=[0]*(R+1)
    for a,A,t,p in seen:
        w=lower[A,top]*uni[t,h]*(-1)**(R-a)
        for i,c in enumerate(p):
            H[i+R-a]+=w*c
    assert H.pop()==0 and H==H[::-1]
    g=[]
    for k in range((R-1)//2+1):
        g.append(H[k]-sum(c*comb(R-1-2*i,k-i) for i,c in enumerate(g)))
    return g

def diffs(seq):
    seq=list(seq)
    out=[]
    while seq:
        out.append(seq[0])
        seq=[b-a for a,b in zip(seq,seq[1:])]
    return out

def mixed(table):
    rows=[diffs(row) for row in table]
    return list(zip(*(diffs(col) for col in zip(*rows))))

for d,h,off in [(7,2,1),(3,4,4)]:
    D,B,n=comb(d,2)+h-1,d-1,(d+h-1)//2
    grid=[[gamma(d,h,off,q,m) for m in range(2*B+1)]
          for q in range(3,3+2*D+1)]
    assert all(row[0][0]==q**comb(d,2)*comb(q+off-1,h-1)
               for q,row in enumerate(grid,3))
    print("rank",d+h,"gamma(3,3)",grid[0][3],flush=True)

    for k in range(n+1):
        A=mixed([[g[k] for g in row[:B+1]] for row in grid[:D+1]])
        vals=[x for row in A for x in row]
        print("gamma",k,"negative, zero, positive, constant:",
              sum(v<0 for v in vals),vals.count(0),sum(v>0 for v in vals),A[0][0])
    for k in range(1,n):
        U=mixed([[g[k]**2 for g in row] for row in grid])
        V=mixed([[g[k-1]*g[k+1] for g in row] for row in grid])
        entries=[(i,j,a,b) for i,(u,v) in enumerate(zip(U,V))
                 for j,(a,b) in enumerate(zip(u,v))]
        W=[a-4*b for i,j,a,b in entries]
        print("Kurtz",k,"negative, zero, positive, constant:",
              sum(w<0 for w in W),W.count(0),sum(w>0 for w in W),W[0],flush=True)
        if all(a>=0 and b>=0 for i,j,a,b in entries):
            print("  exact coefficientwise separation bound, index i,j:",
                  min((Fraction(a,b),i,j) for i,j,a,b in entries if b),flush=True)

    if d==7:
        M,Z=sp.symbols("M Z")
        lead=[]
        deg=[]
        for k in range(n+1):
            A=mixed([[g[k] for g in row[:B+1]] for row in grid[:D+1]])
            i=max(i for i,row in enumerate(A) if any(row))
            deg.append(i)
            lead.append(sp.factor(sum(sp.prod(M-j for j in range(t))*v/factorial(t)
                                      for t,v in enumerate(A[i]))/factorial(i)))
        print("fixed m: q-degrees",deg,"leading coefficients",lead)
        for s in sorted({Fraction(deg[i]-deg[j],j-i)
                         for j in range(1,n+1) for i in range(j)}):
            scores=[e+s*k for k,e in enumerate(deg)]
            ids=[k for k,y in enumerate(scores) if y==max(scores)]
            if len(ids)>1:
                P=sp.factor(sum(lead[k]*Z**(k-ids[0]) for k in ids))
                print("fixed m root scale q^",s,"edge",P,
                      "discriminant",sp.factor(sp.discriminant(P,Z)),flush=True)
```
