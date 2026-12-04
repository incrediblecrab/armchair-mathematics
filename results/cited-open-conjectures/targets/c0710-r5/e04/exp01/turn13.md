```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import xor
from math import gcd, prod, isqrt
from fractions import Fraction as F
from collections import Counter
from time import monotonic
from shutil import which
from sympy import factorint, primerange, Poly, symbols

print("Native arithmetic compiler:", which("g++") or which("clang++"), flush=True)
started = monotonic()

# Try to finish the highest-coverage rank barriers and the actual benchmark
# controls by descent on the same sextics. At bad primes, sieve for local
# CURVE points, not just local Jacobian classes.
high = [
(0,1,2,3,6,7),(0,2,4,5,8,12),(0,1,2,3,8,10),(0,1,3,5,6,8),
(0,2,3,5,8,10),(0,2,3,4,7,10),(0,1,2,3,7,11),(0,1,4,7,10,12),
(0,2,3,4,9,12),(0,1,2,4,7,8),(0,2,3,5,9,12),(0,1,3,4,10,13),
(0,3,4,5,7,10),(0,1,6,7,8,12),(0,2,5,6,11,14),(0,1,5,7,9,11),
(0,1,2,3,5,8),(0,1,3,4,6,8),(0,1,2,5,8,9),(0,1,2,3,5,10),
(0,3,5,6,8,12),(0,1,3,4,8,9),(0,2,3,4,7,9),(0,1,2,6,10,14)]

@lru_cache(maxsize=160000)
def fac(n):
    assert n
    return {int(p):int(v) for p,v in factorint(abs(n)).items()}
@lru_cache(maxsize=100000)
def sf(n):
    return (-1 if n<0 else 1)*prod(p for p,v in fac(n).items() if v%2)
def sq(x):
    x=F(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def affine(S):
    lo,hi=S[0],S[-1]; g=gcd(*(h-lo for h in S))
    return min(tuple((h-lo)//g for h in S),tuple((hi-h)//g for h in reversed(S)))
@lru_cache(None)
def key(H):
    keys=[]
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]; a,b,c=J[:3]; u=b-c; v=b-a
            keys.append(tuple(F(u*(h-a),v*(h-c)) for h in J[3:])+
                        (sf(u*(a-c)*v*prod(h-c for h in H if h!=c)),))
    return min(keys)
bench=tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
controls={}
for S in combinations(bench,7):
    if S[-1]-S[0]<=28:
        for A in combinations(S,6):
            H=tuple(h-A[0] for h in A)
            controls.setdefault(key(H),(H,F(1+24*A[0],24)))
assert len(controls)==84
targets={key(H):(H,None) for H in high}
targets.update(controls)

@lru_cache(maxsize=160000)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    v=0
    while z%p==0: z//=p; v^=1
    if p==2: return v|(((z-1)//2%2)<<1)|(((z*z-1)//8%2)<<2)
    return v|(int(pow(z%p,(p-1)//2,p)!=1)<<1)
def pack(V): return sum(t<<(3*i) for i,t in enumerate(V))
def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1

def curve_image(E,p):
    out={0}  # odd-degree infinity
    def accept(V):
        if not reduce(xor,V): out.add(pack(V))
    def branch(i):
        V=[sc(E[i]-e,p) if j!=i else 0 for j,e in enumerate(E)]
        V[i]=reduce(xor,V)
        return pack(V)
    out.update(branch(i) for i in range(len(E)))
    if not p:
        R=sorted(E)
        for t in (2*R[0]-1,*[a+b for a,b in zip(R,R[1:])],2*R[-1]+1):
            accept([int(t<2*e) for e in E])
        return out
    # In a ball r mod m, a nonzero difference has stable squareclass
    # when its valuation plus (3 at 2, 1 otherwise) is <= v_p(m).
    unitmod=8 if p==2 else p
    stack=[(0,1)]
    while stack:
        r,m=stack.pop()
        stable=m//unitmod
        uncertain=[i for i,e in enumerate(E) if not stable or (r-e)%m==0
                   or (m//gcd(r-e,m))<unitmod]
        if not uncertain:
            accept([sc(r-e,p) for e in E])
        elif len(uncertain)==1 and (r-E[uncertain[0]])%m==0:
            # All other classes are fixed, and their product forces the
            # remaining class, exactly the value at this branch point.
            out.add(branch(uncertain[0]))
        else:
            stack.extend((r+j*m,m*p) for j in range(p))
    if p==2:
        for k in (1,2):
            for u in (1,3,5,7):
                accept([sc(u-2**k*e,2)^sc(2**k,2) for e in E])
    return out

def equations(E):
    S=sorted({2}.union(*(fac(e-f) for e,f in combinations(E,2))))
    G=(-1,*S); m=len(G); d=len(E)-1
    rows={}; imgs={}
    for p in (0,*S):
        I=curve_image(E,p); imgs[p]=I
        B={}
        for t in I: ins(B,t)
        table=[sum(hil(sc(g,p),a,p)<<j for j,g in enumerate(G)) for a in range(8)]
        for t in B.values():
            last=t>>(3*d)
            ins(rows,sum(table[((t>>(3*j))&7)^last]<<(m*j) for j in range(d)))
    assert d*m-len(rows)>=d
    return G,rows,imgs

def local_word(bits,G,p):
    return reduce(xor,(sc(g,p) for i,g in enumerate(G) if bits>>i&1),0)
def surviving(E):
    G,R,imgs=equations(E); m=len(G); n=4*m
    els=[0]
    for i in range(n):
        if i not in R:
            x=1<<i
            for k in sorted(R): x|=((x&R[k]).bit_count()%2)<<k
            assert not any((x&r).bit_count()%2 for r in R.values())
            els += [x^v for v in els]
    def coords(x):
        V=[(x>>(m*j))%(1<<m) for j in range(4)]
        return (*V,reduce(xor,V))
    D=list(map(coords,els))
    for p,I in imgs.items():
        tab=[local_word(b,G,p) for b in range(1<<m)]
        D=[v for v in D if pack([tab[b] for b in v]) in I]
    nbad=len(D)
    for p in primerange(3,104):
        if p in imgs: continue
        ch=[0]+[int(pow(i,(p-1)//2,p)!=1) for i in range(1,p)]
        allowed={0}
        for t in range(p):
            V=[ch[(t-e)%p] for e in E]
            roots=[j for j,e in enumerate(E) if (t-e)%p==0]
            if roots: V[roots[0]]=reduce(xor,V)
            if not reduce(xor,V): allowed.add(sum(a<<i for i,a in enumerate(V)))
        neg=sum(ch[g%p]<<i for i,g in enumerate(G))
        D=[v for v in D if sum(((b&neg).bit_count()%2)<<i for i,b in enumerate(v)) in allowed]
    integers=[prod(g for i,g in enumerate(G) if b>>i&1) for b in range(1<<m)]
    return len(els),nbad,[tuple(integers[b] for b in v) for v in D]

@lru_cache(None)
def erank(L):
    G,R,_=equations(L)
    return 2*len(G)-len(R)-2
def norm(R):
    a,b,c=sorted(R)
    g=prod(p**(2*(v//2)) for p,v in fac(gcd(b-a,c-a)).items())
    return (0,(b-a)//g,(c-a)//g),a,g
X=symbols('X')
@lru_cache(None)
def tors(E):
    out=set(map(F,E)); cur=out.copy()
    for _ in range(2):
        nxt=set()
        for x in cur:
            if all(sq(x-e) for e in E):
                A=[F(isqrt((x-e).numerator),isqrt((x-e).denominator)) for e in E]
                for b,c in product((-1,1),repeat=2):
                    u,v,w=A[0],b*A[1],c*A[2]
                    nxt.add(x+u*v+v*w+w*u)
        cur=nxt-out; out.update(nxt)
    a=-sum(E); b=sum(i*j for i,j in combinations(E,2)); c=-prod(E)
    for z in Poly(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b,X).ground_roots():
        z=F(int(z.p),int(z.q))
        if sq(prod(z-e for e in E)):
            out.add(z)
            for e in E: out.add(e+F(prod(e-f for f in E if f!=e),z-e))
    assert all(sq(prod(z-e for e in E)) for z in out)
    return tuple(sorted(out))

def solve(H,T0):
    fs=list(map(fac,H[1:]))
    c=prod(p**(max(v)+(sum(v)-max(v))%2) for p in set().union(*fs)
           for v in [[f.get(p,0) for f in fs]])
    E=tuple(-c//h for h in H[1:])
    n,bad,D=surviving(E)
    actual=tuple(sf(-e) for e in E)  # Kummer coset of the two sextic infinities
    assert actual in D
    if T0 is not None:
        x=F(c,T0)
        assert all(sq(F(x-e,d)) for e,d in zip(E,actual))
    miss=0; Ts=set(); special=None
    for ds in D:
        opts=[]
        for nsel in (3,4):
            for I in combinations(range(5),nsel):
                w=sf(prod(ds[i] for i in I)); R=[E[i] for i in I]
                if nsel==3: A=w; roots=[A*r for r in R]
                else:
                    t=R[0]; A=w*prod(t-r for r in R[1:])
                    roots=[-A//(t-r) for r in R[1:]]
                L,a,k=norm(roots)
                opts.append((max(L),L,a,k,I,A))
        for _,L,a,k,I,A in sorted(opts):
            if erank(L): continue
            if ds==actual: special=L
            for z in tors(L):
                u=a+k*z
                if len(I)==3: x=F(u,A)
                elif u: x=E[I[0]]+F(A,u)
                else: continue
                if x and all(x!=e and sq((x-e)/v) for e,v in zip(E,ds)):
                    Ts.add(F(c,x))
            break
        else: miss+=1
    assert all(sq(prod(t+h for h in H)) for t in Ts)
    if T0 is not None and (special is not None or not miss): assert T0 in Ts
    return n,bad,len(D),miss,tuple(sorted(Ts)),special

hist=Counter(); misses=Counter(); full={}; mx=1
smallcontrol=0
for k,(H,T0) in targets.items():
    if monotonic()-started>245: break
    n,b,s,m,ts,special=solve(H,T0)
    group="benchmark" if k in controls else "other high coverage"
    hist[group,"tested"]+=1; hist[group,"Selmer candidates"]+=n
    hist[group,"after bad places"]+=b; hist[group,"after all local places"]+=s
    hist[group,"unresolved cosets"]+=m; misses[group,m]+=1
    if special is not None: hist[group,"infinity coset solved"]+=1
    if not m:
        hist[group,"complete"]+=1; full[H]=tuple(map(str,ts))
    mx=max(mx,max((t.denominator for t in ts),default=1))
    if k in controls and smallcontrol<2:
        print("Control H, known genuine T, Selmer/bad/all-local/unresolved, infinity-coset quotient:",
              H,str(T0),n,b,s,m,special,flush=True)
        smallcontrol+=1
print("Coverage diagnostics:",sorted(hist.items()))
print("Unresolved covering classes per curve histogram:",sorted(misses.items()))
print("Complete lists (add the six branches and the two points at infinity):",full)
print("Maximum reduced denominator of finite nonbranch points listed in these representatives:",mx)
print("Distinct elliptic rank computations:",erank.cache_info())
```
