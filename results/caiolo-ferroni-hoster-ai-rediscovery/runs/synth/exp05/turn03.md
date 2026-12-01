```python
from itertools import combinations, combinations_with_replacement
from math import comb, factorial
from time import monotonic
import sympy as sp

x = sp.Symbol("x")

def gamma(c):
    d = len(c)-1
    g = []
    for i in range(d//2+1):
        g.append(c[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def sturm(c):
    p = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    a = p.sqf_part()
    d = a.degree()
    b = a.diff()
    seq = [a]
    while b:
        seq.append(b)
        r = a.prem(b if b.LC()>0 else -b)
        a,b = b,-r.primitive()[1]
    def var(s):
        s=[v>0 for v in s if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (d,var([(-1)**p.degree()*p.LC() for p in seq]),
            var([p.TC() for p in seq]),var([p.LC() for p in seq]))

def dual_chow(w,longlines):
    # Theorem 4.1, grouping the penultimate flats by the primal
    # closure Y of their complement U and by t=|U|.
    n=len(w)
    N=sum(w)
    E=(1<<n)-1
    lines={sum(1<<j for j in L) for L in longlines}
    for i,j in combinations(range(n),2):
        a=(1<<i)|(1<<j)
        if not any(a&b==a for b in lines):
            lines.add(a)
    F=[0]+[1<<i for i in range(n)]+sorted(lines)+[E]
    r=[0]+[1]*n+[2]*len(lines)+[3]
    size=[sum(w[j] for j in range(n) if b>>j&1) for b in F]
    top=len(F)-1
    sub=[[j for j in range(i+1) if F[i]&F[j]==F[j]] for i in range(top+1)]
    bits=8*((factorial(N).bit_length()+N+8)//8+1)
    B=1<<bits
    def pack(c):
        return int.from_bytes(b''.join(v.to_bytes(bits//8,'little') for v in c),'little')
    def unpack(v,d):
        bs=v.to_bytes((d+1)*(bits//8),'little')
        return [int.from_bytes(bs[i:i+bits//8],'little') for i in range(0,len(bs),bits//8)]
    # At (X,l), contract primal flat X, keeping l additional primal loops.
    H=[None]*(top+1)
    H[top]=[1]
    e=[1]
    for j in range(1,N+1):
        e=[(i+1)*(e[i] if i<len(e) else 0)+(j-i)*(e[i-1] if i else 0)
           for i in range(j)]
        H[top].append(pack(e))
    for X in reversed(range(top)):
        base={}
        raw={}
        kernels={}
        for Y in range(X,top+1):
            if F[Y]&F[X]!=F[X]: continue
            q=r[Y]-r[X]
            v=size[Y]-size[X]
            lower=[Z for Z in sub[Y] if Z in base]
            # Count unordered bases in each contracted restriction.
            if q:
                b=sum(base[Z]*(size[Y]-size[Z]) for Z in lower if r[Z]+1==r[Y])
                assert b%q==0
                base[Y]=b//q
            else:
                base[Y]=1
            ind=[0]*(q+1)
            for Z in lower+[Y]:
                ind[r[Z]-r[X]]+=base[Z]
            # Sum (-1)^|I| over independent I subset U, all U of size t.
            # Subtract proper closures to select cl(U)=Y in the contraction.
            a=[sum((-1)**i*b*comb(v-i,t-i) for i,b in enumerate(ind) if i<=t)
               for t in range(v+1)]
            for Z in lower:
                for t,z in enumerate(raw[Z]):
                    a[t]-=z
            raw[Y]=a
            kernels[Y]=[(-1)**q*z for z in a]
            assert min(kernels[Y])>=0
            if Y==top:
                mu=sum((-1)**(q-i)*b for i,b in enumerate(ind))
        vals=[]
        H[X]=vals
        for ell in range(size[X]+1):
            num=0
            for Y,weights in kernels.items():
                q=r[Y]-r[X]
                total=ell+size[Y]-size[X]
                for t in range(q+2,len(weights)):
                    if weights[t]:
                        z=weights[t]*H[Y][total-t]
                        num+=(z<<((t-q)*bits))-(z<<bits)
            v,rem=divmod(num,B-1)
            assert rem==0
            vals.append(mu+v)
            if ell<size[X]:
                for Y,a in kernels.items():
                    kernels[Y]=[a[0]]+[u+v for u,v in zip(a,a[1:])]+[a[-1]]
    c=unpack(H[0][0],N-4)
    assert c==c[::-1] and min(c)>0
    return c

def private(s,counts,m,h,allheavy=False):
    # Side coordinates (1,-p,0), (0,1,-q), (1,0,-r).
    # p=1,3,3^2,...; q=1,5,5^2,...; r=s,7,7^2,...
    # A private transversal is dependent precisely when r=p*q.
    sides=[]
    w=[m,5,5]
    lines=[]
    for cnt,(i,j) in zip(counts,[(0,1),(1,2),(0,2)]):
        a=list(range(len(w),len(w)+cnt))
        sides.append(a)
        w += [h]+[h if allheavy else 1]*(cnt-1)
        lines.append([i,j]+a)
    if s==1:
        lines.append([a[0] for a in sides])
    return dual_chow(w,lines)

def fano(relax,weights):
    lines={tuple(sorted((i-1,j-1,(i^j)-1))) for i,j in combinations(range(1,8),2)}
    if relax:
        lines.remove((0,1,2))
    return dual_chow(list(weights)+[1]*4,lines)

def check(label,c):
    g=gamma(c)
    cert=sturm(g)
    k=(len(c)-1)//2
    if cert!=(k,k,0,0) or g[-1]<=0:
        print("CHECK",label,"H* ascending",c,"Sturm H*",sturm(c),flush=True)
        return False
    return True

assert private(1,(1,1,1),1,2)[:3]==[200,2284802,497987887]
assert private(2,(1,1,1),16,3)[:3]==[1827,6361482784716,2263617433013617020]
print("Independent penultimate-flat calculation matches both triangle checkpoints.",flush=True)
start=monotonic()
params=list(combinations_with_replacement(range(1,9),3))+[(1,1,40),(1,5,24),(3,7,31),(12,12,12)]
passed=increased=0
for w in params:
    a,b=[fano(s,w) for s in (False,True)]
    passed+=sum(check(("Fano",s,w),c) for s,c in enumerate((a,b)))
    increased+=all(u<v for u,v in zip(a,b))
    assert b[0]-a[0]==w[0]*w[1]*w[2]
    if w in [(1,1,1),(2,3,4),(1,1,40)]:
        print("Fano line weights",w,"degree",len(a)-1,
              "gamma pair" if w[2]<10 else "constant terms",
              (gamma(a),gamma(b)) if w[2]<10 else (a[0],b[0]),flush=True)
print("Fano: pairs",len(params),"certified simple negative",passed,
      "strict coefficientwise increases",increased,"seconds",round(monotonic()-start,1),flush=True)

passed=increased=total=0
degrees=[]
for counts in [(2,2,2),(3,3,3),(4,4,4),(2,3,4),(2,3,6)]:
    for m,h,allheavy in [(1,2,False),(5,2,False),(16,2,False),(1,3,False),
                        (5,3,False),(16,3,False),(5,2,True),(5,3,True)]:
        a,b=[private(s,counts,m,h,allheavy) for s in (1,2)]
        total+=1
        passed+=sum(check(("private",s,counts,m,h,allheavy),c) for s,c in enumerate((a,b),1))
        increased+=all(u<v for u,v in zip(a,b))
        degrees.append(len(a)-1)
        assert b[0]-a[0]==h**3
        if counts==(2,3,6) and (m,h,allheavy)==(5,3,True):
            print("asymmetric all-heavy sample","degree",len(a)-1,
                  "first three",a[:3],b[:3],"gamma Sturm",sturm(gamma(a)),sturm(gamma(b)),flush=True)
print("Private sides: pairs",total,"degree range",(min(degrees),max(degrees)),
      "certified simple negative",passed,"strict coefficientwise increases",increased,
      "elapsed",round(monotonic()-start,1),flush=True)
```
