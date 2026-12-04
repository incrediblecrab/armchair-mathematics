```python
from fractions import Fraction
from itertools import product
from math import comb

# Certify bounds even with arbitrarily many dummy coordinates.
# A dummy's drop is nonpositive: extend an optimal old pairing by
# pairing opposite values of the dummy. This also proves B(padded) <= B(old).
#
# For exact degree d put g=2^(d-1). Every Walsh coefficient is in (1/g)Z
# by the even nonconstant Mobius coefficients in 0/1 variables. A relevant
# coordinate has influence >= 1/g: its nonzero derivative has degree <= d-1,
# and fixing outside a maximal monomial leaves at least one nonzero entry
# on every such face. Total influence <= d, so at most M=d*g bits matter.

def revcost(h):
    n = len(h)-1
    a, b = h[:], h[::-1]
    i = j = total = 0
    while i <= n and j <= n:
        if a[i] == 0:
            i += 1
        elif b[j] == 0:
            j += 1
        else:
            t = min(a[i], b[j])
            total += t*(i-j)**2
            a[i] -= t
            b[j] -= t
    return total

def integer_mean_lb(h):
    # For integer pair residual R, E[R] = n-2*E[weight].
    # (R-k)(R-k-1) >= 0 at k=floor(E[R]). This lower bound survives
    # arbitrary dummy padding, since the residual mean is unchanged.
    mass = sum(h)
    if not mass:
        return 0
    s = sum((len(h)-1-2*i)*a for i,a in enumerate(h))
    k, r = divmod(s, mass)
    return mass*k*k + (2*k+1)*r

def pooled_costs(n, H, need_lb):
    parent = child = lower = 0
    for h in H:
        parent += revcost(h)
        for v in ([(n-i)*h[i] for i in range(n)],
                  [(i+1)*h[i+1] for i in range(n)]):
            child += revcost(v)
            if need_lb:
                lower += integer_mean_lb(v)
    return parent, child, lower

def profiles(d):
    g = 1 << (d-1)
    # q_j = g * signed level-j sum. Negating the output and complementing
    # all inputs let q_0 and q_1 be nonnegative without changing any cost.
    for mu, a, u, v in product(range(g+1), range(g*g+1), (-1,1), (-1,1)):
        even, odd = g*(u+v)//2, g*(u-v)//2
        if mu*mu + a + abs(odd-a) + abs(even-mu) > g*g:
            continue
        for b in (range(-g*g,g*g+1) if d == 4 else (even-mu,)):
            allq = (mu, a, b, odd-a, even-mu-b)
            if any(allq[d+1:]):
                continue
            q = allq[:d+1]
            if mu*mu + sum(map(abs,q[1:])) <= g*g:
                yield q

def min_energy(a, slots):
    # Minimum sum of squares of `slots` integers summing to a.
    k,r = divmod(abs(a),slots)
    return slots*k*k + r*(2*k+1)

def certify(d):
    g = 1 << (d-1)
    M = d*g
    caps = [[comb(n,k) for k in range(n+1)] for n in range(M+1)]
    R = [[sum((-1)**l*comb(j,l)*comb(d-j,k-l)
              for l in range(max(0,k-d+j),min(j,k)+1))
          for k in range(d+1)] for j in range(d+1)]
    best, padded, counts = {}, None, [0]*(M+1)
    for q in profiles(d):
        raw = [g*caps[d][k]+sum(a*row[k] for a,row in zip(q,R))
               for k in range(d+1)]
        eligible = False
        for n in range(d,M+1):
            if not eligible:
                # A profile must first occur at some active arity n.
                # Parseval costs g^2. The influence budget must pay n*g
                # there (in units of 1/g^2), but NOT at later padded arities.
                if n*g > d*g*g - d*q[0]**2 - sum(
                        (d-j)*abs(q[j]) for j in range(1,d+1)):
                    break
                E = [min_energy(a,comb(n,j)) for j,a in enumerate(q)]
                eligible = (sum(E) <= g*g and
                    n*g <= d*g*g - sum((d-j)*e for j,e in enumerate(E)) and
                    all(0 <= z <= 2*g*b and z%(2*g)==0 for z,b in zip(raw,caps[n])))
            if eligible:
                counts[n] += 1
                h = [z//(2*g) for z in raw]
                N,C,L = pooled_costs(n,[h,[b-a for b,a in zip(caps[n],h)]],n==M)
                D = n*N-C
                if n not in best or D > best[n][0]:
                    best[n] = (D,q,N,C)
                if n==M:
                    # For true arity > M, choose M coordinates containing
                    # every relevant bit. Parent B <= B_M. Discard all
                    # other (dummy) drops. Pool these M marked coordinates;
                    # their padded children still satisfy the integer mean
                    # lower bound for each (output class, fixed bit value).
                    U = M*N-L
                    if padded is None or U > padded[0]:
                        padded = (U,q,N,L)
            # Adding a dummy convolves the signed and unsigned histograms
            # with (1,1), also for a candidate not yet realizable at n.
            if n < M:
                raw = [x+y for x,y in zip([0]+raw,raw+[0])]
    nstar = max(best,key=lambda n: Fraction(best[n][0],2**n))
    print("degree",d,"arity cutoff",M,"eligible profiles at cutoff",counts[M])
    print("  finite maximum upper bound on Δ/d:",Fraction(best[nstar][0],d*2**nstar),
          "arity",nstar,"level sums times grid",best[nstar][1])
    U,q,N,L = padded
    print("  all arities above cutoff: Δ/d <=",Fraction(U,d*2**M),
          "maximizing relaxed profile",q,
          "B at cutoff",Fraction(N,2**M),"pooled child lower sum",Fraction(L,2**M))
    print("  arities where pooled screen alone exceeds K=2:",
          [(n,str(Fraction(v[0],d*2**n))) for n,v in best.items() if v[0]>2*d*2**n])
    print(flush=True)

for d in range(1,5):
    certify(d)
```
