```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import xor
from fractions import Fraction as F
from collections import Counter
from math import gcd, lcm, prod, isqrt, comb
from sympy import factorint, Poly, symbols

# Try to bypass the rank barrier without changing the six-hit curves:
# a genus-two Jacobian of rank >=2 can still have a rank-zero elliptic
# quotient. Search EVERY branch-pairing involution that lifts over Q.
def sq(z):
    z=F(z)
    return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
def sqrtq(z):
    return F(isqrt(z.numerator),isqrt(z.denominator))
@lru_cache(None)
def fac(n):
    assert n
    return {int(p):int(v) for p,v in factorint(abs(n)).items()}
def sf(z):
    z=F(z); n=z.numerator*z.denominator
    return (-1 if n<0 else 1)*prod(p for p,v in fac(n).items() if v%2)
def aff(S):
    lo,hi=S[0],S[-1]; g=gcd(*(h-lo for h in S))
    f=tuple((h-lo)//g for h in S); r=tuple((hi-h)//g for h in reversed(S))
    return (f,lo,g) if f<=r else (r,hi,-g)
@lru_cache(None)
def char(n):
    return int(n<0)|sum((v%2)<<(1+(2,3,5,7,11,13,17,19,23).index(p)) for p,v in fac(n).items())
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
def model(H):
    best=M=None
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]; a,b,c=J[:3]; u=b-c; v=b-a
            twist=char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            key=tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(twist,)
            if best is None or key<best: best,M=key,(u,-u*a,v,-v*c)
    return best,M
def mob(M,z):
    a,b,c,d=M
    if z is None: return F(a,c) if c else None
    return F(a*z+b,c*z+d) if c*z+d else None
def inv(M):
    a,b,c,d=M
    return d,-b,-c,a
def pairings(I):
    if not I: yield (); return
    for i in range(1,len(I)):
        for t in pairings(I[1:i]+I[i+1:]):
            yield ((I[0],I[i]),)+t
match=list(pairings(tuple(range(6))))
assert len(match)==15

def split_models(H):
    # For the three pairs (a,b), solve t*ab-r*(a+b)-s=0.
    # The involution is z -> (rz+s)/(tz-r). Its fixed points and
    # its two lifts to the sextic are rational exactly if r^2+st is square.
    for pairs in match:
        ((i,j),(k,m),(v,w))=pairs
        A,B=H[i],H[j]; C,D=H[k],H[m]; E,G=H[v],H[w]
        t=A+B-C-D; r=A*B-C*D; s=t*A*B-r*(A+B)
        if t*E*G-r*(E+G)!=s: continue
        if not t:
            assert r and A+B==C+D==E+G
            M=(2,-A-B,0,1); ell=1
        else:
            discr=r*r+s*t
            if discr<=0 or isqrt(discr)**2!=discr: continue
            e=isqrt(discr)
            M=(t,-r-e,t,-r+e)
            beta=F(r-e,t)
            ell=sf(prod(beta-h for h in H))
        roots=[mob(M,F(h)) for h in H]
        assert all(x is not None and x for x in roots)
        assert all(roots[i]==-roots[j] for i,j in pairs)
        den=lcm(*(x.denominator for x in roots))
        num=gcd(*(int(x*den) for x in roots))
        a,b,c,d=M; M=(den*a,den*b,num*c,num*d)
        U=tuple(sorted({int(abs(x)*den/num)**2 for x in roots}))
        assert len(U)==3
        # The transformed curve is Y^2=ell*prod(X^2-u for u in U)
        # up to a rational-square rescaling of the Y coordinate.
        yield M,ell,U

@lru_cache(maxsize=100000)
def sc(z,p):
    assert z
    if not p: return int(z<0)
    v=0
    while z%p==0: z//=p; v^=1
    if p==2: return v|(((z-1)//2%2)<<1)|(((z*z-1)//8%2)<<2)
    return v|(int(pow(z%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    if p==2: return ((a>>1 & b>>1)^(a & b>>2)^(a>>2 & b))&1
    return ((a&b&((p-1)//2))^(a & b>>1)^(a>>1 & b))&1
def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B: B[k]=x; return
        x^=B[k]
def norm(R):
    a,b,c=sorted(R)
    g=prod(p**(2*(v//2)) for p,v in fac(gcd(b-a,c-a)).items())
    return (0,(b-a)//g,(c-a)//g),a,g
@lru_cache(None)
def rankbd(E):
    dif=[fac(a-b) for a,b in combinations(E,2)]
    S=sorted({2}.union(*dif)); G=[-1]+S; m=len(G); rows={}
    for p in [0]+S:
        B={}; dim=1 if not p else 3 if p==2 else 2
        for i,e in enumerate(E):
            V=[sc(e-f,p) if j!=i else 0 for j,f in enumerate(E)]
            V[i]=reduce(xor,V)
            ins(B,V[0]|(V[1]<<3)|(V[2]<<6))
        if p and len(B)<dim:
            depth=max(f.get(p,0) for f in dif)
            def probes():
                yield from range(-10,30)
                for k in range(depth+4):
                    for e in E:
                        for u in range(1,min(55,max(9,2*p+1))):
                            if u%p:
                                yield e+p**k*u
                                yield e-p**k*u
            seen=set(E)
            for x in probes():
                if x in seen: continue
                seen.add(x); a,b,c=(sc(x-e,p) for e in E)
                if not a^b^c: ins(B,a|(b<<3)|(c<<6))
                if len(B)==dim: break
        assert len(B)<=dim
        tab=[sum(hil(sc(g,p),v,p)<<i for i,g in enumerate(G)) for v in range(8)]
        for t in B.values():
            c=t>>6
            ins(rows,tab[(t&7)^c]|(tab[((t>>3)&7)^c]<<m))
    ub=2*m-len(rows)-2
    assert ub>=0
    return ub

xx=symbols('xx')
@lru_cache(None)
def tors(E):
    # Complete torsion x-list by Mazur for full rational 2-torsion:
    # successive halves through order eight, plus order three and its
    # translates by E[2] (covering possible order six).
    out=set(map(F,E)); cur=out.copy()
    for _ in range(2):
        nxt=set()
        for x in cur:
            if all(sq(x-e) for e in E):
                A=[sqrtq(x-e) for e in E]
                for b,c in product((-1,1),repeat=2):
                    u,v,w=A[0],b*A[1],c*A[2]
                    nxt.add(x+u*v+v*w+w*u)
        cur=nxt-out; out.update(nxt)
    a=-sum(E); b=sum(i*j for i,j in combinations(E,2)); c=-prod(E)
    psi=Poly(3*xx**4+4*a*xx**3+6*b*xx**2+12*c*xx+4*a*c-b*b,xx)
    for z in psi.ground_roots():
        z=F(int(z.p),int(z.q))
        if sq(prod(z-e for e in E)):
            out.add(z)
            for e in E: out.add(e+F(prod(e-f for f in E if f!=e),z-e))
    assert all(sq(prod(z-e for e in E)) for z in out)
    return tuple(sorted(out))

raw={}; mods={}; ids={}; rep={}
for r in combinations(range(1,29),5):
    S=(0,)+r; H,b,d=aff(S)
    if H not in mods:
        key,M=model(H); k=ids.setdefault(key,len(ids)); mods[H]=k,M
        if k not in rep or (H[-1],H)<(rep[k][-1],rep[k]): rep[k]=H
    raw[S]=(H,b,d)
assert len(rep)==48197
def hit(a,q):
    return tuple(i for i in range(57) if (z:=a+i*q)>=0 and isqrt(z)**2==z)
bench=hit(1,24)
controls={mods[aff(S)[0]][0] for P in combinations(bench,7) if P[-1]-P[0]<=28 for S in combinations(P,6)}
assert len(controls)==84

cert={}; detail={}; anysplit=set(); hist=Counter(); nmodels=0
for k,H in rep.items():
    for M,ell,U in split_models(H):
        anysplit.add(k); nmodels+=1
        for flip in (False,True):
            # w=ell*X^2, or w=(-ell*prod(U))/X^2.
            c=-ell*prod(U) if flip else ell
            R=[c//u if flip else c*u for u in U]
            L,a,g=norm(R); ub=rankbd(L); hist[ub]+=1
            if ub: continue
            Z={None,*map(F,H),mob(inv(M),None),mob(inv(M),F(0))}
            for v in tors(L):
                w=a+g*v
                if flip and not w: continue
                u=F(c,w) if flip else w/c
                if sq(u):
                    t=sqrtq(u)
                    Z.update((mob(inv(M),t),mob(inv(M),-t)))
            Z={z for z in Z if z is None or sq(prod(z-h for h in H))}
            Z=frozenset(mob(mods[H][1],z) for z in Z)
            assert k not in cert or cert[k]==Z
            cert[k]=Z
            detail.setdefault(k,(H,M,ell,U,int(flip),L,tuple(map(str,tors(L)))))
print("Projective classes with split involution, involutions, elliptic rank-bound histogram:",
      len(anysplit),nmodels,sorted(hist.items()),flush=True)
print("Complete sextic classes via rank-zero elliptic quotients:",len(cert))
print("Of 84 known rank>=2 benchmark classes: split, complete:",
      len(controls&anysplit),len(controls&cert.keys()))
for k in sorted(controls&cert.keys(),key=rep.get)[:8]:
    print("Benchmark class certificate (H, frame, twist, squared roots, reciprocal, elliptic model, torsion x):",detail[k])

six={}; maxden=1; large={}; nd=Counter(); ns=0; win6=set()
for S,(H,b,d) in raw.items():
    k,M=mods[H]
    if k not in cert: continue
    ns+=1; six[S]=set()
    for t in cert[k]:
        z=mob(inv(M),t)
        if z is None: continue
        T=-d*z-b; a,q=T.numerator,T.denominator
        maxden=max(maxden,q)
        if q>10000:
            nd[q]+=1
            for j in range(S[-1]-56,1):
                key=a+q*j,q
                if key not in large: large[key]=hit(*key)
        if all((v:=a+q*h)>=0 and isqrt(v)**2==v for h in S):
            six[S].add((a,q))
            win6.update((a+j*q,q) for j in range(S[-1]-56,1))
covered=0; realized={}; win7=set()
for r in combinations(range(1,29),6):
    P=(0,)+r
    for j in range(7):
        S=P[:j]+P[j+1:]; s=S[0]; R=tuple(h-s for h in S)
        if R not in six: continue
        covered+=1
        for a,q in six[R]:
            a-=s*q
            if all((v:=a+h*q)>=0 and isqrt(v)**2==v for h in P):
                realized.setdefault(P,set()).add((a,q))
                win7.update((a+j*q,q) for j in range(P[-1]-56,1))
        break
print("Translated sextuples, incident seven-hit patterns, absent certificate in THIS test:",
      ns,covered,comb(28,6)-covered)
print("Realizable sextuples, realizable seven-hit patterns, q among seven-hit realizations:",
      sum(bool(x) for x in six.values()),len(realized),sorted({q for v in realized.values() for a,q in v}))
print("First explicit realized patterns and progressions:",sorted(realized.items())[:5])
print("Maximum denominator, q>10000 multiplicities and windows:",maxden,sorted(nd.items()),len(large))
allwins={w:hit(*w) for w in win6|win7|set(large)}
print("Distinct 57-term windows from six / seven genuine hits:",len(win6),len(win7))
print("Maximum square count, benchmark indices, strict wins:",
      max(map(len,allwins.values()),default=None),bench,
      [(a,q,hs) for (a,q),hs in sorted(allwins.items()) if len(hs)>len(bench)])
```
