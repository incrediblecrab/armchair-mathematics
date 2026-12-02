```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from collections import Counter
from itertools import groupby

X = 1 << 110
C = [(-1)**j * ((X**(j+1)-1)//(X-1)) for j in range(21)]
A = [(-X)**j for j in range(21)]
DB = [1]
for q in range(1,21):
    DB.append(-sum(comb(q,j)*C[q-j]*DB[j] for j in range(q)))

@cache
def layer(P,q):
    if not P or P[-1][1]==0:
        return (DB[q],)
    m,s=P[-1]
    lo=[0]*s
    for k in range(min(m,s-1)+1):
        for j,z in enumerate(layer(P[:-1],q+k)[:s-k]):
            lo[j+k]+=comb(m,k)*z
    top=-sum(v*C[s-j] for j,v in enumerate(lo))
    for k in range(q):
        top-=comb(q,k)*sum(z*C[s+q-j-k] for j,z in enumerate(layer(P,k)))
    return (*lo,top)

def nested(n,a,b,c):
    P=((n-c,n-c-1),(c-b,n-b-2),(b-a,n-a-3),(a,n-5))
    r=n-5
    L=layer(P,0)
    h=sum(L[j]*(A[r-j]-C[r-j]) for j in range(r))
    co=[]
    for _ in range(r):
        h,z=divmod(h,X)
        co.append(z)
    assert h==0 and co==co[::-1]
    g=[]
    for k in range((r-1)//2+1):
        g.append(co[k]-sum(z*comb(r-1-2*i,k-i) for i,z in enumerate(g)))
    return g

def flags(n,a,b,c):
    caps,ends,groups=(2,3,4),(a,b,c,n),(a,b-a,c-b,n-c)
    cnt=Counter()
    def visit(t,path,ways):
        if len(path)==4:
            cnt[path[1:]]+=ways
            return
        tight=max((i for i in range(3) if sum(t[:i+1])==caps[i]),default=-1)
        for j in range(tight+1,4):
            avail=groups[j]-t[j]
            if not avail: continue
            u=t.copy()
            u[j]+=1
            last=max((i for i in range(3) if sum(u[:i+1])==caps[i]),default=-1)
            size=(ends[last] if last>=0 else 0)+sum(u[last+1:])
            visit(u,(*path,size),ways*avail)
    visit([0]*4,(),1)
    for (i,j,k),v in cnt.copy().items():
        den=(i-1)*(j-i)*(k-j)
        assert v%den==0
        cnt[i,j,k]=v//den
    return cnt

def calibration(n):
    w={}
    for a in range(2,n-2):
        for b in range(a+1,n-1):
            for c in range(b+1,n):
                key=(a,b,c)
                g=nested(n,*key)
                counts=flags(n,*key)
                pivot=counts.pop(key)
                for k,v in counts.items():
                    for j,z in enumerate(w[k]):
                        g[j]-=v*z
                w[key]=tuple(Fraction(z,pivot) for z in g)
    den=lcm(*(z.denominator for v in w.values() for z in v))
    layer.cache_clear()
    return den,{k:tuple(int(den*z) for z in v) for k,v in w.items()}

# Group the SAME calibrated rank-five flags about their central plane P.
# Within P use rank-three pair packing; above P the rank-two quotient
# partitions n-b. Condition on the largest line within P.
@cache
def profiles(b):
    ans=set()
    for ell in range(2,b):
        base=[Fraction(0)]*b
        base[2]=comb(b,2)
        def block(v,a,num):
            v[2]-=comb(a,2)*num
            v[a]+=num
        block(base,ell,1)
        def record(*changes):
            v=base.copy()
            for a,x in changes:
                block(v,a,x)
            assert all(x>=0 for x in v)
            ans.add(tuple(v))
        record()
        E=comb(b,2)-comb(ell,2)
        F=comb(b-ell,2)
        I=range(3,min(ell,b-ell+1)+1)
        for a in I:
            e,f=comb(a,2),comb(a-1,2)
            record((a,min(Fraction(E,e),Fraction(F,f))))
            for t in range(3,a):
                h,j=comb(t,2),comb(t-1,2)
                det=e*j-f*h
                x,y=Fraction(E*j-F*h,det),Fraction(F*e-E*f,det)
                if min(x,y)>=0:
                    record((a,x),(t,y))
    out=[]
    for v in ans:
        d=lcm(*(Fraction(z).denominator for z in v))
        out.append((d,tuple((a,int(d*a*z)) for a,z in enumerate(v) if z)))
    return out

@cache
def parts(s,low=1):
    if not s: return ((),)
    return tuple((i,)+p for i in range(low,s+1) for p in parts(s-i,i))

def plane_vectors(n,W):
    d=len(next(iter(W.values())))
    planes=[]
    for b in range(3,n-1):
        # For a fixed quotient partition, minimizing the linear score over
        # relaxed line counts is attained at one of the recorded vertices.
        for den,row in profiles(b):
            costs=[None]+[tuple(sum(m*W[a,b,b+u][i] for a,m in row)
                                for i in range(d)) for u in range(1,n-b)]
            for P in parts(n-b):
                if len(P)<2: continue
                vec=tuple(sum(costs[u][i] for u in P) for i in range(d))
                planes.append((vec,den,b,row,P))
    return planes

for n in range(10,21):
    den,W=calibration(n)
    U=W[2,3,4]
    d=len(U)-1
    vecs=plane_vectors(n,W)
    # Exact dot products in arbitrary-size integers; short-circuit on an
    # adverse relaxed vertex. Report also the simplest adverse plane type.
    grid=sorted({Fraction(k,4)*Fraction(2)**e for e in range(-19,5) for k in (4,5,6,7)})
    out=[]
    for q in grid:
        f=tuple((-q.numerator)**i*q.denominator**(d-i) for i in range(d+1))
        dot=lambda v:sum(a*b for a,b in zip(v,f))
        u=dot(U)
        if not u: continue
        s=1 if u>0 else -1
        bad=next(((b,row,P,div) for v,div,b,row,P in vecs if s*dot(v)<=0),None)
        out.append((s,q,bad))
    groups=[list(v) for _,v in groupby(out,key=lambda t:t[0])]
    print("n",n,"#relaxed plane types",len(vecs),"sign runs",len(groups),
          "endpoints",all(v[0]>0 for v,*_ in vecs),all(v[-1]>0 for v,*_ in vecs))
    for j,g in enumerate(groups[1:-1],1):
        good=[v for v in g if v[2] is None]
        if good:
            q=min((v[1] for v in good),key=lambda q:q.numerator.bit_length()+q.denominator.bit_length())
            print(" gap",j,"certified",-q,"grid passes",len(good))
        else:
            _,q,bad=g[len(g)//2]
            print(" gap",j,"no grid pass; sample",-q,"witness (b, scaled a*y_a, partition, scale)",bad)
    print(flush=True)
```
