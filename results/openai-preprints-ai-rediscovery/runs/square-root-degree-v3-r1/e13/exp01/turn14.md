```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from math import comb, gcd

# Revisit the ternary cuts with three light inputs and b suffix inputs.
# A slice at any reachable state is itself Boolean of degree d <= B//4.
# Enforce Boolean biased Parseval on EACH slice before optimizing the
# three readouts jointly. All calculations, including the upper bound,
# use integers.

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def minsq(z, m):
    q, r = divmod(z, m)
    return (m-r)*q*q + r*(q+1)**2

biases = [(1,2)] + [(a,q) for q in range(3,10) for a in range(1,q)
                     if gcd(a,q)==1]

@lru_cache(None)
def profiles(b,d):
    # For indicator g of a state readout, let p_j count its ones on
    # suffix layer j. Then sum p_j z^j = (1+z)^(b-d) sum c_k z^k:
    # expand g in 0/1 monomials, and each T contributes
    # z^|T| (1+z)^(b-|T|). Thus all c_k are integers.
    c = [0]*(d+1)
    order = sorted(range(d+1),key=lambda j:min(j,d-j))
    out = set()
    counts = Counter()

    def rec(t):
        if t < len(order):
            k = order[t]
            if 2*k <= d:
                base = sum(c[i]*C(b-d,k-i) for i in range(k))
                cap = C(b,k)
            else:
                base = sum(c[i]*C(b-d,i-k) for i in range(k+1,d+1))
                cap = C(b,d-k)
            for x in range(-base,cap-base+1):
                c[k] = x
                rec(t+1)
            return
        if any(not 0 <= sum(c[k]*C(b-d,j-k) for k in range(d+1)) <= C(b,j)
               for j in range(b+1)):
            return
        counts["box"] += 1
        # G(p)=E_p[g]=sum beta_j p^j, with p=P(bit=true).
        beta = [sum(c[k]*(-1)**(j-k)*C(d-k,j-k) for k in range(j+1))
                for j in range(d+1)]
        for a,q in biases:
            # Z_l is the sum, over |S|=l, of the integers
            # q^(d-l) E_p[Delta_S g], p=a/q.  Expand in monomials
            # centered at p; these products are mutually orthogonal.
            z = [sum(beta[j]*C(j,l)*a**(j-l)*q**(d-j) for j in range(l,d+1))
                 for l in range(d+1)]
            h = a*(q-a)
            remaining = z[0]*(q**d-z[0]) - sum(
                h**l*minsq(z[l],C(b,l)) for l in range(1,d+1))
            # Replacing a minimum-square integer list by any other with
            # the same sum changes its square mass by an even integer.
            if remaining < 0 or remaining % (2*h):
                return
        counts["biased Parseval"] += 1
        # F(t)=2G((1-t)/2)-1. Store the constant, linear, and degree-d
        # diagonal Fourier coefficients with denominator 2^(d-1).
        den = 1<<(d-1)
        mu = sum(beta[j]*(1<<(d-j)) for j in range(d+1))-den
        slope = -sum(j*beta[j]*(1<<(d-j)) for j in range(1,d+1))
        top = (-1)**d * beta[d]
        out.add((top,mu,slope))
    rec(0)
    print("b,d",b,d,"indicator profiles",dict(counts),"projected triples",len(out),
          flush=True)
    return sorted(out)

def canon(r):
    names = {}
    return tuple(names.setdefault(x,len(names)) for x in r)

perms = [[sum(((x>>p[i])&1)<<i for i in range(3)) for x in range(8)]
         for p in permutations(range(3))]
routes = [r for r in product(range(3),repeat=8) if max(r)==2 and r==canon(r)
          and all(r<=canon(r[t] for t in p) for p in perms)]
assert len(routes)==210

def prefix_rows(r):
    return [tuple(sum((-1)**((u&x).bit_count()) for x in range(8) if r[x]==s)
                  for s in range(3)) for u in range(8)]

@lru_cache(None)
def rewards(b,d,gamma,mass):
    out = {}
    for top,mu,slope in profiles(b,d):
        z = gamma*mu + 2*mass*slope
        if top not in out or z>out[top][0]:
            out[top] = (z,mu,slope)
    return out

def joint(b,B,r):
    # A prefix mask has cost at most 3. Consequently with B=4d+j
    # the ONLY coupled constraints are on the top suffix layer:
    # the three top coefficients must annihilate every prefix row
    # of cardinality >j. This condition on their SUM over degree-d
    # suffix masks is necessary, not claimed sufficient.
    d,j = divmod(B,4)
    R = prefix_rows(r)
    mass = R[0]
    gamma = tuple(sum(R[1<<i][s] for i in range(3)) for s in range(3))
    T = [rewards(b,d,g,m) for g,m in zip(gamma,mass)]
    eq = [R[u] for u in range(1,8) if u.bit_count()>j and any(R[u])]
    if not eq:
        tops = tuple(max(t,key=lambda z:t[z][0]) for t in T)
    elif any(eq[0][0]*v[1] != eq[0][1]*v[0] for v in eq[1:]):
        z = max(T[0],key=lambda z:sum(t[z][0] for t in T))
        tops = (z,z,z)
    else:
        v = eq[0]
        if 0 in v:
            a = v.index(0)
            i,k = [x for x in range(3) if x!=a]
            z = max(T[i],key=lambda z:T[i][z][0]+T[k][z][0])
            tops = tuple(max(T[a],key=lambda t:T[a][t][0]) if u==a else z
                         for u in range(3))
        else:
            best = None
            for x,(a,_,_) in T[0].items():
                for y,(b1,_,_) in T[1].items():
                    z,rem = divmod(-v[0]*x-v[1]*y,v[2])
                    if not rem and z in T[2]:
                        cand = (a+b1+T[2][z][0],(x,y,z))
                        if best is None or cand>best:
                            best = cand
            tops = best[1]
    assert all(sum(a*x for a,x in zip(v,tops))==0 for v in eq)
    return (sum(T[s][tops[s]][0] for s in range(3)),r,
            [(tops[s],)+T[s][tops[s]][1:] for s in range(3)])

for b in (7,8,9,10,11,12,14):
    for d in (3,4):
        den = 8*(1<<(d-1))
        for j in range(4):
            B=4*d+j
            vals=[joint(b,B,r) for r in routes]
            bad=sum(v[0]**2 > B*den**2 for v in vals)
            high=max(vals)
            print("suffix",b,"budget",B,"uncertified ternary cuts",bad,
                  "largest certified upper",f"{high[0]}/{den}",
                  "extremal relaxed (route, [top,mu,slope] numerators)"
                  if bad else "",high[1:] if bad else "",flush=True)
```
