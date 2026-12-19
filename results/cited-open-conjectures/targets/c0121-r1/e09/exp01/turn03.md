```python
from collections import defaultdict, Counter
from functools import cache
from itertools import product
from math import comb, factorial
import sympy as sp

# u,v,w,t,h are powers of 15,57,17,13,35; the 07 power is handled
# by the independent shifted binomial factor from the preceding turn.
A,B,C,F,e = xs = sp.symbols("A B C F e")
Y = 1+e
polys = (A*C+(B+e)*Y, F*Y+C, A*F*e+A*C+B+e,
         A+B+e, C*(A+e)+B*Y)
rad = 32
def enc(ex):
    k=0
    for i in ex:
        k=k*rad+i
    return k
fac = [[(enc(ex),int(z)) for ex,z in sp.Poly(p,*xs).terms()] for p in polys]
def mul(P,S):
    Q={}
    for i,y in S:
        for j,z in P.items():
            k=i+j
            Q[k]=Q.get(k,0)+y*z
    return Q

# Color the u+w+t+h labeled slots by A, B, or O. O contributes e.
# For the Ferrers board, a hit is:
#     U,W: B or O;    H: B only;    T: never.
# m counts A-colored W slots (non-hits). The coefficient G_m counts
# colorings at fixed (a,b,J), with J the total number of hits.
@cache
def coloring(u,w,t,h):
    P={(0,0,0,0):1}
    for size,options in (
        (u,((1,0,0,0),(0,1,1,0),(0,0,1,0))),
        (w,((1,0,0,1),(0,1,1,0),(0,0,1,0))),
        (t,((1,0,0,0),(0,1,0,0),(0,0,0,0))),
        (h,((1,0,0,0),(0,1,1,0),(0,0,0,0)))):
        for _ in range(size):
            Q=defaultdict(int)
            for (a,b,J,m),n in P.items():
                for p,q,r,s in options:
                    Q[a+p,b+q,J+r,m+s]+=n
            P=Q
    grouped={}
    for (a,b,J,m),n in P.items():
        grouped.setdefault((a,b,J),{})[m]=n
    return grouped

# Independent permanent computation for the Ferrers identity:
# rows U,W,H,T in that order; columns B,O,A in that order.
# Hit cells receive x, non-hit cells of W receive z, all others 1.
def permanent_row(u,w,t,h,a,b,J):
    kinds="U"*u+"W"*w+"H"*h+"T"*t
    cols="B"*b+"O"*(len(kinds)-a-b)+"A"*a
    @cache
    def dp(mask,left):
        i=mask.bit_count()
        if left<0 or left>len(cols)-i:
            return Counter()
        if i==len(cols):
            return Counter({0:1})
        r=kinds[i]
        out=Counter()
        for j,c in enumerate(cols):
            if mask>>j&1:
                continue
            hit=(r in "UW" and c in "BO") or (r=="H" and c=="B")
            for m,n in dp(mask|1<<j,left-int(hit)).items():
                out[m+int(r=="W" and not hit)]+=n
        return out
    d=factorial(a)*factorial(b)*factorial(len(cols)-a-b)
    out=dp(0,J)
    assert all(n%d==0 for n in out.values())
    return {m:n//d for m,n in out.items()}

counts=Counter()
example=None
all_G=set()
def check(P,ns):
    global example
    u,v,w,t,h=ns
    n=u+w+t+h
    rebuilt={}
    for (a,b,J),G in coloring(u,w,t,h).items():
        K=n-a-b
        co=tuple(G.get(i,0) for i in range(min(G),max(G)+1))
        if len(co)>=3:
            from math import gcd
            d=gcd(*co)
            norm=tuple(i//d for i in co)
            all_G.add(min(norm,norm[::-1]))
        for f in range(v+max(G)+1):
            c=u+w+h+v-f-J
            # H(e)=e^K (1+e)^(J-w+f) [s^f](1+s)^v G(1+e+es).
            # Expand per actual term so a negative prefactor never causes
            # symbolic division. k is the number of W slots supplying F.
            row=Counter()
            for m,g in G.items():
                for k in range(max(0,f-v),min(m,f)+1):
                    exp=J-w+f+m-k
                    assert exp>=0 and c>=0
                    weight=g*comb(v,f-k)*comb(m,k)
                    for i in range(exp+1):
                        row[K+k+i]+=weight*comb(exp,i)
            assert row
            for q,z in row.items():
                key=enc((a,b,c,f,q))
                assert key not in rebuilt
                rebuilt[key]=z
            counts["projected rows"]+=1
            counts["negative formal prefactors"]+=int(J-w+f<0)
            if (example is None and min(ns)>0 and 0<f<v+max(G)
                    and len(co)>=3 and co[1]**2>4*co[0]*co[2]
                    and len(row)>=4):
                assert permanent_row(u,w,t,h,a,b,J)==G
                example=(ns,(a,b,c,f),J,K,G,sorted(row.items()))
    assert P==rebuilt,ns
    counts["power tuples"]+=1
    counts["coefficients"]+=len(P)
def visit(P,ns,first,left):
    check(P,ns)
    if left:
        for j in range(first,5):
            n=list(ns);n[j]+=1
            visit(mul(P,fac[j]),tuple(n),j,left-1)
visit({0:1},(0,)*5,0,7)
print("exact projected-row identity:",dict(counts))
print("mixed example (powers, ABCF, J, K, G_m, projected E-row):",example)

# Check the coefficient of the Ferrers permanent, including repeated columns,
# for all small boards with at least one of each row type.
pc=0
for u,w,t,h in product(range(1,5),repeat=4):
    if u+w+t+h<=7:
        for (a,b,J),G in coloring(u,w,t,h).items():
            assert G==permanent_row(u,w,t,h,a,b,J)
            pc+=1
print("independent Ferrers permanent coefficient comparisons:",pc)
for co in all_G:
    p=sp.Poly.from_list(co,e)
    assert all(s.count_roots(-sp.oo,0)==s.degree() for s,_ in p.sqf_list()[1])
print("distinct nontrivial normalized G profiles checked by exact roots:",len(all_G))
```
