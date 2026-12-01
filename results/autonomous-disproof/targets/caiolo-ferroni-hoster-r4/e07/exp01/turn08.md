```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd
import sympy as sp

# Independent defining-kernel calculation, not the cyclic-subset H recurrence.
# Multiplicities on (1,2,4,8,14,16,22,27) are (m,l,1,1,1,1,1,1).
# The row functionals 8 and 16 give triangles meeting at column 27.
cols = (1,2,4,8,14,16,22,27)

def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def rank(s):
    span = {0}
    for i,v in enumerate(cols):
        if s>>i&1 and v not in span:
            span |= {w^v for w in span}
    return len(span).bit_length()-1

rk = [rank(s) for s in range(256)]
single_coloops = [sum(bit for bit in (1<<i for i in range(8))
                       if s&bit and rk[s^bit]<rk[s]) for s in range(256)]

@lru_cache(None)
def mobius_coeffs(S,T):
    # For cyclic labelled multisets c <= b with supports T,S, the
    # interval matroid is (N_b/c)^*. By Whitney's subset formula its
    # Mobius number is sum_J (-1)^(|b|-|c|-|J|), where J is independent
    # in N_b/c. Divide by the Mobius sign to get a positive integer.
    # An independent J uses each direction at most once and none from T.
    z = [0]*4
    for J in submasks(S^T):
        j = J.bit_count()
        if rk[T|J]==rk[T]+j:
            z[J&3] += (-1)**(rk[S]-rk[T]+j)
    return z

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

@lru_cache(None)
def sturm(g):
    a = primitive(list(g))
    seq = [a]
    if len(a)>1:
        seq.append(primitive([i*a[i] for i in range(1,len(a))]))
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            k = len(a)-len(b)
            c = a[-1] if b[-1]>0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for i,v in enumerate(b):
                a[k+i] -= c*v
            a = primitive(a)
        if not a:
            sq = sp.Poly.from_list(list(reversed(g)),sp.Symbol('t'),domain=sp.ZZ).sqf_part()
            return sturm(tuple(map(int,reversed(sq.all_coeffs()))))
        seq.append([-x for x in a])
    def variations(xs):
        signs = [z>0 for z in xs if z]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return (len(seq[0])-1,
            variations((-1)**(len(p)-1)*p[-1] for p in seq),
            variations(p[0] for p in seq))

def separators(g):
    d = len(g)-1
    out = []
    for e in range(8,-80,-1):
        a,b = -(1<<max(e,0)),1<<max(-e,0)
        val = sum(c*a**i*b**(d-i) for i,c in enumerate(g))
        if len(out)<d-1 and val*(-1)**(d-len(out)-1)>0:
            out.append((a,b,val))
    return out

def run(name, maxm, lim):
    N = max(m+lim(m)+6 for m in range(maxm+1))
    w = N+factorial(N).bit_length()+3
    B = 1<<w
    mask = B-1
    C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
    # For each small-column mask and first multiplicity store only cyclic
    # states, in order of increasing second multiplicity.
    table = [[[] for _ in range(maxm+1)] for s in range(64)]
    stats,distinct = Counter(),set()
    endpoints = []
    for m in range(maxm+1):
        for l in range(lim(m)+1):
            flags = int(m>0)+2*int(l>0)
            for s in range(64):
                S = (s<<2)|flags
                if single_coloops[S]&((s<<2)|int(m==1)|(2*int(l==1))):
                    continue
                r = m+l+s.bit_count()-rk[S]
                if not S:
                    table[0][0].append((0,0,0,1,1))
                    continue
                # K=(chi^rev)^sgn=mu_{-x} zeta_{-1}, and
                # (x*delta-K) H = (x-1)*delta by Definitions 2.4 and 3.1.
                # Let U=zeta_{-1} H, and let L be its proper-subset sum.
                # Then (x-1)H_b = L_b + sum_{c<b} |mu_bc| x^gap U_c,
                # counting each labelled cyclic c separately.
                L = W = musum = 0
                abs_mu = {}
                for t in submasks(s):
                    for p in range(m+1):
                        cm = C[m][p]
                        for q,T,rc,h,u in table[t][p]:
                            if q>l:
                                break
                            k = r-rc
                            assert k>0
                            if T not in abs_mu:
                                a0,a1,a2,a3 = mobius_coeffs(S,T)
                                abs_mu[T] = a0+m*a1+l*a2+m*l*a3
                                assert abs_mu[T]>0
                            cnt = cm*C[l][q]
                            z = cnt*abs_mu[T]
                            if k&1:
                                L -= cnt*h
                                musum -= z
                            else:
                                L += cnt*h
                                musum += z
                            W += (z*u)<<(w*k)
                assert musum==-1    # diagonal mu_bb=1
                H,rem = divmod(L+W,B-1)
                assert rem==0 and H>0 and H>>(w*r)==0
                table[s][m].append((l,S,r,H,H+L))
                if not (s==63 and m and l and r>=9):
                    continue
                h = [(H>>(w*i))&mask for i in range(r)]
                assert r==m+l+1 and h==h[::-1] and h[0]==abs_mu[0]
                g = []
                for i in range((r-1)//2+1):
                    g.append(h[i]-sum(c*C[r-1-2*j][i-j] for j,c in enumerate(g)))
                assert min(g)>0
                g = tuple(g)
                d,vm,v0 = sturm(g)
                stats[len(g)-1==d,vm==d,v0==0] += 1
                distinct.add((r,g))
                endpoints.append(r)
                if vm-v0!=d:
                    print("DEFINITION-VERIFIED DEFICIT",cols,(m,l,1,1,1,1,1,1),
                          "rank",r,"H ascending",h,"gamma ascending",g,
                          "Sturm",(d,vm,v0),flush=True)
                    return False
                if (m,l)==(14,1) and name=="two weights":
                    assert g==(112,4781652,2432921384,159156213799,2497483499820,
                               11368601619530,14486004363376,3613645325895)
                    print("Independent rank-16 check: H ascending",h,"gamma",g,
                          "scaled separator evaluations (a,b,b^d G(a/b))",separators(g),
                          "Sturm",(d,vm,v0),flush=True)
                if (m,l) in ((16,16),(62,1)):
                    print("Endpoint (m,l)",(m,l),"rank",r,"gamma constant/leading",
                          (g[0],g[-1]),"Sturm",(d,vm,v0),flush=True)
    print(name,"tested",sum(stats.values()),"distinct (rank,gamma)",len(distinct),
          "rank range",(min(endpoints),max(endpoints)),
          "(square-free,V(-inf)=degree,V(0)=0)",dict(stats),flush=True)
    return True

if run("two weights",32,lambda m:32-m):
    run("one long weight",62,lambda m:1)
```
