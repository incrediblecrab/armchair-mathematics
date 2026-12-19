```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt, lcm
from time import monotonic
from sympy import factorint

T = (0,1,49,51,65)
P = (1,19,29,33,46,53)
shared = (0,1,4,19,29,33,38,46,52,53,55)
panels = [("induced quintet",T),("paired sextet",P),("four-mask intersection",shared)]
panels += [(f"mask extra {i},{j}",tuple(sorted((*shared,i,j))))
           for i,j in product((8,12),(30,39))]

# On the actual lift z=x+37>37, the two free squares give
# s=(z-12)/(z+12)=(x+25)/(x+49). Verify whether the unique
# six-form twist adds information beyond the original paired hits.
forms = ((-1,7),(1,7),(5,-1),(5,1),(2,-1),(2,1))
back = tuple(F(25*a+49*b,a+b) for a,b in forms)
assert tuple(sorted(back)) == P
print("unique twist, after dividing each form by its value at s=1:",
      "indices on pullback",tuple(map(int,back)),
      "; exactly the original sextet, not an exclusion",flush=True)

# Look for a complete-list route using the paper's rational genus-one
# covers (Lemma 18), first on T itself, then on its four actual lifts.
# For each rational factor pair f+,f- and g+,g-, a given t specifies
# four square classes. If any corresponding twisted product quartic
# has rank-zero Jacobian, that twist has only finitely many t.
# Here the four trivial t discs/classes are a diagnostic, NOT assumed
# to exhaust the locally soluble twists.
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(k)) for p,k in factorint(abs(n)).items())
@lru_cache(None)
def sf(n):
    assert n
    out = -1 if n<0 else 1
    for p,k in fac(n):
        if k&1:
            out *= p
    return out
def sqrtq(q):
    if q < 0:
        return None
    a,b=q.as_integer_ratio()
    x,y=isqrt(a),isqrt(b)
    return F(x,y) if x*x==a and y*y==b else None
def integral(b,c):
    a=lcm(b.denominator,c.denominator)
    return (a,int(a*b),int(a*c))

@lru_cache(None)
def splittings(J,i):
    a,b,c = J
    h,m = F(b-a,c-b),F(i-c,c-b)
    D = (m*(1+m),(1+m)*(m+h+1),m*(m+h+1))
    out = []
    for j,d in enumerate(D,1):
        alpha=sqrtq(d)
        if alpha is None:
            continue
        Q=[]
        for v in (alpha,-alpha):
            if j==1:
                B,C=2*(m+v),-2*v*h-2*m*h-h-1-2*m-2*v
            elif j==2:
                B,C=2*(m+v),h+1
            else:
                B,C=2*(m-v),-h-1-2*m+2*v
            Q.append(integral(B,C))
        (A,B,C),(D,E,G)=Q
        lead=A*D
        assert tuple(F(v,lead) for v in
                     (A*E+B*D,A*G+B*E+C*D,B*G+C*E,C*G)) == (
                     4*m,-2*(h+4*m+2*m*h+1),4*m*(h+1),(h+1)**2)
        out.append((j,tuple(Q)))
    return tuple(out)

def evalq(f,M,N):
    a,b,c=f
    return a*M*M+b*M*N+c*N*N

@lru_cache(None)
def charts(p):
    m = 256 if p==2 else p**(3 if p<=7 else 2)
    R = {x*x%m for x in range(m)}
    V = {x*x%m for x in range(0,m,p)}
    return m,R,tuple((x,x*x%m) for x in R),tuple((x,x*x%m) for x in V)

@lru_cache(120000)
def possible(p,e,c,f):
    m,R,A,B=charts(p)
    return (e in R or f in R or
            any((e*x2+c*x+f)%m in R for x,x2 in A) or
            any((e+c*x+f*x2)%m in R for x,x2 in B))

@lru_cache(40000)
def image(c,b):
    D=c*c-4*b
    ps=sorted({p for n in (b,D) for p,k in fac(n) if p<=101}|{2})
    places=[(p,charts(p)[0]) for p in ps]
    div=[1]
    for p,k in fac(b):
        div += [p*v for v in div]
    count=0
    for v in div:
        for e in (v,-v):
            f=b//e
            if e<0 and f<0 and (c<=0 or D<0):
                continue
            if all(possible(p,e%m,c%m,f%m) for p,m in places):
                count+=1
                if count==8:
                    return 8
    return count

@lru_cache(None)
def minimize(c,b):
    g=1
    for p,k in fac(b):
        t=k//4
        if c and t:
            z=abs(c)
            v=0
            while z%p==0:
                z//=p
                v+=1
            t=min(t,v//2)
        g*=p**t
    return c//(g*g),b//g**4

@lru_cache(None)
def zero_rank(c,b):
    D=c*c-4*b
    assert b and D
    models={(c,b)}
    if D>0 and isqrt(D)**2==D:
        roots=(0,(-c+isqrt(D))//2,(-c-isqrt(D))//2)
        for r in roots:
            v,w=(r-t for t in roots if t!=r)
            models.add(minimize(v+w,v*w))
    for a,B in sorted(models,key=lambda v:len(fac(v[1]))):
        left=image(a,B)
        if left<8 and left*image(-2*a,a*a-4*B)<8:
            return True
    return False

@lru_cache(None)
def jac(f,g,d):
    # For y²=d*f*g, the split into two quadratics gives a rational
    # 2-torsion point: y²=x(x²+c*x+b), b=d² Res(f,g).
    A,B,C=f
    D,E,G=g
    c=B*E-2*(A*G+C*D)
    b=(A*G-C*D)**2-(A*E-B*D)*(B*G-C*E)
    assert c*c-4*b==(B*B-4*A*C)*(E*E-4*D*G)
    return minimize(d*c,d*d*b)

@lru_cache(None)
def profile(J,k,j,l,h):
    f=dict(splittings(J,k))[j]
    g=dict(splittings(J,l))[h]
    a,b,c=J
    proj=[(1,0),(0,1),(1,1),F(c-a,c-b).as_integer_ratio()]
    witnesses=[]
    for M,N in proj:
        yes=[]
        for i,v in enumerate(f):
            for ii,w in enumerate(g):
                d=sf(evalq(v,M,N)*evalq(w,M,N))
                model=jac(v,w,d)
                if zero_rank(*model):
                    yes.append((i,ii,d,model))
        witnesses.append(tuple(yes))
    return tuple(witnesses)

start=monotonic()
for label,S in panels:
    hist=Counter()
    ranked=[]
    unfinished=False
    for J in combinations(S,3):
        splits=[(k,d,Q) for k in S if k not in J for d,Q in splittings(J,k)]
        for (k,j,_),(l,h,_) in combinations(splits,2):
            if k==l:
                continue
            if monotonic()-start>244:
                unfinished=True
                break
            key=(J,k,j,l,h)
            w=profile(*key)
            score=sum(bool(v) for v in w)
            hist[score]+=1
            if score:
                ranked.append((score,key,tuple(v[:1] for v in w)))
        if unfinished:
            break
    print(label,"rational-cover choices by number of trivial t values with",
          "a certified finite twist (out of four):",dict(sorted(hist.items())),
          "partial" if unfinished else "exhaustive for rational choices",flush=True)
    for row in sorted(ranked,key=lambda r:(-r[0],r[1]))[:4]:
        print(" priority (score, (base triple, extra k/type, extra l/type),",
              "one (factor signs, twist, minimized (c,b)) per t):",row,flush=True)
    if unfinished:
        break
print("distinct cover choices tested",profile.cache_info().currsize,
      "distinct Jacobian models tested",zero_rank.cache_info().currsize,
      "elapsed",round(monotonic()-start,1),
      "; no incomplete twist list used as an exclusion")
```
