```python
# Try to rule out arbitrary-length catalog cycles and arbitrary full-degree partners.
# Write t=p(1-p), v=q(1-q), K(p)=1/t-3, W(p)=max(3,K(p)).
# Test R_h(p)^2 W(q) <= W(p), first where R_h>1, then everywhere.
# For ANY full-degree m-input gate g this inequality holds: the centered,
# variance-one signed sum Z of m input bits has E[Z^4]=3+(K(p)-3)/m.
# Conditional Jensen given g yields E[Z^4] >= Corr(Z,g)^4 K(q).
# Choose signs aligned with the derivatives: Corr(Z,g)^2=R_g(p).
import itertools as I, math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

cat={}
xs=[np.arange(1<<n,dtype=np.int32) for n in range(11)]
wt=[np.array([j.bit_count() for j in a.tolist()]) for a in xs]
def add(t,w):
    n=len(t).bit_length()-1
    a=np.array(t,dtype=np.int32)
    for i in range(n):
        b=a.reshape(-1,2,1<<i)
        b[:,1,:]-=b[:,0,:]
    nz=np.flatnonzero(a)
    if not len(nz): return
    d=int(max(wt[n][nz]))
    if not d: return
    def sums(idx,j):
        return tuple(np.bincount(wt[n][idx]-j,weights=a[idx],minlength=d+1-j).astype(int).tolist())
    H=sums(nz,0)
    D=[sums(idx,1) for i in range(n) if len(idx:=nz[(nz&(1<<i))!=0])]
    cat.setdefault((d,H,tuple(sorted(D))),w)
perms=[[sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)] for pi in I.permutations(range(4))]
seen=set()
for k in range(65536):
    if k in seen: continue
    ones=[i for i in range(16) if (k>>i)&1]
    seen.update(sum(1<<pi[i] for i in ones) for pi in perms)
    add((k>>xs[4])&1,k)
base=[]
for j in range(1024):
    z=j&1
    B=[(j>>(1+3*i))&7 for i in range(3)]
    base.append(z^int(any(B[i]==7*(1-z) and B[(i+1)%3] not in (0,7) for i in range(3))))
base=np.array(base,dtype=np.int32)
triples=list(I.combinations_with_replacement(range(4),3))
for B in I.product(triples,repeat=3):
    if B!=min(B,B[1:]+B[:1],B[2:]+B[:2]): continue
    for z in range(4):
        pat=(z,)+sum(B,())
        n=sum(v>=2 for v in pat)
        j=np.full(1<<n,sum((v&1)<<i for i,v in enumerate(pat)),dtype=np.int32)
        k=0
        for i,v in enumerate(pat):
            if v>=2:
                j^=((xs[n]>>k)&1)<<i
                k+=1
        add(base[j],''.join(map(str,pat)))

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)
def sc(c,a): return trim(c*v for v in a)
def sub(a,b): return trim(u-v for u,v in I.zip_longest(a,b,fillvalue=0))
def mul(a,b):
    if not a or not b: return ()
    s=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): s[i+j]+=x*y
    return trim(s)
def refl(a):
    return tuple((-1)**i*sum(math.comb(j,i)*a[j] for j in range(i,len(a))) for i in range(len(a)))
def neg(a): return tuple(-v for v in a)
for d,H,D in cat:
    assert (d,(1-H[0],)+neg(H[1:]),tuple(sorted(map(neg,D)))) in cat
    assert (d,refl(H),tuple(sorted(neg(refl(c)) for c in D))) in cat

C=[[math.comb(n,j) for j in range(n+1)] for n in range(40)]
F=[math.factorial(n) for n in range(40)]
@lru_cache(maxsize=32768)
def bern(a):
    n=len(a)-1
    u=[v*F[j]*F[n-j]*(1<<(n-j)) for j,v in enumerate(a)]
    return tuple(sum(C[i][j]*u[j] for j in range(i+1)) for i in range(n+1))
def split(b):
    left,right=[],[]
    while b:
        h=len(b)-1
        left.append(b[0]<<h)
        right.append(b[-1]<<h)
        b=[v+w for v,w in zip(b,b[1:])]
    return left,right[::-1]
def maybe_pos(b,depth):
    if not b or max(b)<=0: return False
    if b[0]>0 or b[-1]>0 or depth==0: return True
    return any(maybe_pos(c,depth-1) for c in split(b))
def squares(D):
    terms=list(Counter(c for c in D if any(c)).items())
    choices=[]
    for c,m in terms:
        b=bern(trim(c))
        choices.append((m,) if min(b)>=0 else (-m,) if max(b)<=0 else (-m,m))
    out=set()
    for signs in I.product(*choices):
        s=trim(sum(m*c[i] for m,(c,_) in zip(signs,terms)) for i in range(len(D[0])))
        out.add(mul(s,s))
    return out
t=(0,1,-1)
omt=sub((1,),sc(3,t))
x=sp.Symbol("x")
fallbacks=0
def joint(polys):
    # Find a rational point where all polynomials are strictly positive,
    # or certify none exists. The dyadic recursion is only a fast path.
    if any(not a for a in polys): return None
    def walk(bs,i,n):
        global fallbacks
        if any(max(b)<=0 for b in bs): return None
        if all(b[0]>0 for b in bs): return Fraction(i,2<<n)
        if all(b[-1]>0 for b in bs): return Fraction(i+1,2<<n)
        if n<12:
            children=list(map(split,bs))
            a=walk([u for u,v in children],2*i,n+1)
            if a is not None: return a
            return walk([v for u,v in children],2*i+1,n+1)
        fallbacks+=1
        lo,hi=sp.Rational(i,2<<n),sp.Rational(i+1,2<<n)
        ps=[sp.Poly.from_list(list(reversed(a)),gens=x,domain=sp.QQ) for a in polys]
        z=ps[0]
        for f in ps[1:]: z*=f
        z=z.sqf_part()
        for b in (lo,hi):
            if z.eval(b)==0: z=z.exquo(sp.Poly(x-b,x,domain=sp.QQ))
        eps=(hi-lo)/2**32
        while True:
            iv=[pair for pair,_ in z.intervals(inf=lo,sup=hi,eps=eps)]
            gaps=list(zip([lo]+[b for a,b in iv],[a for a,b in iv]+[hi]))
            if all(a<b for a,b in gaps): break
            eps/=2**32
        for a,b in gaps:
            p=(a+b)/2
            if all(f.eval(p)>0 for f in ps): return Fraction(int(p.p),int(p.q))
        return None
    return walk([bern(a) for a in polys],0,0)

normalized=[k for k in cat if k[1][0]==0 and sum(any(c) for c in k[2])>k[0]]
print("catalog, normalized nonautomatic profiles",len(cat),len(normalized),flush=True)
def run(only_passer):
    fail=[]
    tested=0
    for k in normalized:
        d,H,D=k
        v=mul(H,sub((1,),H))
        dv=sc(d,v)
        den=mul(dv,dv)
        omv=sub((1,),sc(3,v))
        active=False
        for S in squares(D):
            ts=mul(t,S)
            A=sub(ts,dv)
            if only_passer and not maybe_pos(bern(A),20): continue
            active=True
            num=mul(ts,ts)
            w=None
            for X,Y in [(sc(3,num),den),(mul(omv,num),mul(v,den))]:
                # R_h^2 W_j(q)>max(3,K(p)) iff both inequalities are strict.
                es=[sub(X,sc(3,Y)),sub(mul(t,X),mul(omt,Y))]
                if only_passer: es.append(A)
                w=joint(es)
                if w is not None: break
            if w is not None:
                fail.append((cat[k],d,w))
                break
        tested+=active
    print("R>1 filter",only_passer,"active",tested,"failed profiles by degree",
          dict(Counter(d for _,d,_ in fail)),"first failures",fail[:8],
          "cumulative exact-root fallbacks",fallbacks,flush=True)
run(True)
run(False)
```
