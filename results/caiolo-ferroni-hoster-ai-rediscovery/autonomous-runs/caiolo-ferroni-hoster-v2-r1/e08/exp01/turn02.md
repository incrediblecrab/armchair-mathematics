```python
from collections import defaultdict, Counter
from sympy.polys.rings import ring
from sympy import QQ

# Symbolic rank-5 singleton-level sweep over ALL odd prime powers q >= 5.
# z=q-q0, so positive constant and nonnegative coefficients certify positivity.
R,z = ring("z", QQ)
O,I = R.zero,R.one

def symbolic_singletons(eta,q0):
    q = z+q0
    def div(a,b):
        return R(a).exquo(R(b))
    def positive(a):
        return a.get((0,),0)>0 and all(v>=0 for v in a.values())
    def normal(k,e,A):
        # Number of vectors of any one prescribed norm with character A.
        if k==0:
            return I if A==0 else O
        if k%2:
            return q**(k-1) + eta**(k//2)*e*A*q**(k//2)
        return q**(k-1) + eta**(k//2)*e*q**(k//2-1)*(q-1 if A==0 else -1)
    def linecount(d):
        return sum((q**i for i in range(d)),O)
    def types(n):
        return [(k,e,c) for k in range(n+1)
                for e in ((1,-1) if k else (1,))
                for c in ([0,1,-1,None] if k<n else [0,1,-1])]
    def points(n,u):
        k,e,c=u
        return q**(n-1) if c is None else q**(n-k)*normal(k,e,eta*c)
    def hyper(n,u):
        k,e,c=u
        s=n-k
        raw=defaultdict(lambda:O)
        if s:
            if c is not None:
                raw[k,e,c] += q**(k+1)*(q**s-1)
            else:
                if s>=2:
                    raw[k,e,None] += q**(k+1)*(q**s-q)
                for C in (0,1,-1):
                    raw[k,e,C] += (q-1)*q**k*(I if C==0 else div(q-1,2))
        if k:
            for A in (1,-1):
                count=div(q-1,2)*normal(k,e,A)
                if not count:
                    continue
                if c is None:
                    offsets={None:q}
                elif c==0:
                    offsets={0:I,A:q-1}
                else:
                    zeros=1+eta*A*c
                    offsets={0:R(zeros),1:div(q-zeros-A,2),-1:div(q-zeros+A,2)}
                for C,v in offsets.items():
                    raw[k-1,e*A,C] += count*v
            iso=normal(k,e,0)-1
            if iso:
                raw[k-2,e*eta,c] += iso
                raw[k-2,e*eta,None] += (q-1)*iso
        row={v:div(w,q-1) for v,w in raw.items() if w}
        assert set(row)<=set(types(n-1)) and sum(row.values(),O)==q*linecount(n)
        assert all(positive(w) for w in row.values())
        return row

    M,sp,flags,results={},{},{},{}
    for n in range(5):
        for u in types(n):
            key=n,u
            p=points(n,u)
            if n==0:
                sp[key]=bool(p)
            else:
                D=hyper(n,u)
                M[n,u,n-1]=D
                for j in range(n-2,-1,-1):
                    a=defaultdict(lambda:O)
                    for v,b in D.items():
                        for w,m in M[n-1,v,j].items():
                            a[w]+=b*m
                    M[n,u,j]={w:div(b,linecount(n-j)) for w,b in a.items()}
                assert M[n,u,0].get((0,1,0),O)==p
                gaps=[p-points(n-1,v) for v in D]
                sp[key]=all(gaps)
                if sp[key]:
                    assert all(positive(w) for w in gaps),(eta,n,u,gaps)
            f=[O]*(1<<n)
            if sp[key]:
                f[0]=I
                for j in range(n):
                    for v,m in M[n,u,j].items():
                        if sp[j,v]:
                            for h,b in enumerate(flags[j,v]):
                                f[(1<<j)+h] += m*b
            flags[key]=f
            if n!=4 or not sp[key]:
                continue
            b=f.copy()
            for j in range(4):
                for h in range(16):
                    if h&(1<<j):
                        b[h]-=b[h^(1<<j)]
            A,B,C=b[15],b[14]+b[13]+b[11],b[10]
            results[u]=(p,A,B,C)
    def certified(form,label):
        bad=[]
        constants=[]
        for u,(p,A,B,C) in results.items():
            w=form(A,B,C)
            if not positive(w):
                bad.append((u,str(w)))
            constants.append(w.get((0,),0))
        print(label,"certified",len(results)-len(bad),"of",len(results),
              "minimum constant",min(constants),"exceptions",bad[:2])
    print("chi(-1),q0,spanning singleton types:",eta,q0,len(results))
    certified(lambda A,B,C:(q-1)*B-2*A-(q-1)**2*C,"strong dense separator D")
    certified(lambda A,B,C:(q-1)*B-A-(q-1)**2*C,"-G(1-q)")
    certified(lambda A,B,C:B**2-8*A*C,"B^2-8AC")
    certified(lambda A,B,C:q*B**2-(8*q+12)*A*C,"q B^2-(8q+12)AC")
    # Compact reproducible certificate specifically for the sparse types:
    # dense cases are already covered by the rank-5 density theorem in the log.
    threshold=q**3+q**2+q+1
    sparse={}
    for u,(p,A,B,C) in results.items():
        margin=p-threshold
        if not (margin==O or positive(margin)):
            assert positive(-margin),(u,margin)
            d=(q-1)*B-2*A-(q-1)**2*C
            sparse[u]=d
    print("strictly subthreshold types and D(q0):",
          [(u,int(p.get((0,),0))) for u,p in sparse.items()])
    if sparse:
        print("minimum coefficient by z-degree over strictly subthreshold D:",
              [str(min(p.get((i,),0) for p in sparse.values()))
               for i in range(1+max(p.degree() for p in sparse.values()))])
    # Certify a sufficient density bound for arbitrary nonsingleton S:
    # for k>=2 take the sum of any TWO DIFFERENT prescribed level sizes.
    failed=[]
    for k in (2,3,4):
        for e in (1,-1):
            for a,b in ((0,1),(0,-1),(1,1),(1,-1),(-1,-1)):
                diff=points(4,(k,e,a))+points(4,(k,e,b))-threshold
                if not positive(diff):
                    failed.append((k,e,a,b,str(diff)))
    print("two distinct level density bound (k>=2, centered) exceptions:",failed)
    print("FIELD CLASS COMPLETE",flush=True)

symbolic_singletons(1,5)
symbolic_singletons(-1,7)
```
