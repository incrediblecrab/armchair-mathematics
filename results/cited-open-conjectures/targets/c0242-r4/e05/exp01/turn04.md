```python
from collections import Counter
from math import comb, prod
from sympy import prevprime

# Can one exclude an entire prime-power tower h=p^a?
# At reference H=p^(k-1), lift X -> X^(p^b) modulo p^k.
# Indeed (1+X)^(pN) = (1+X^p+pR)^N = (1+X^p)^N mod p^(v_p(N)+1).
# At p=2 this gives the extra bit needed to halve the central coefficient.
def reference(p, k):
    H = p**(k-1)
    L = p**k
    M = 2*L if p == 2 else L
    unit, v = 1, 0
    powers = [p**i for i in range(k + 2)]
    signed = {0}  # Padding; repeated sites will also be allowed in this sieve.
    for j in range(1, H+1):
        a, b = 2*H-j+1, j
        while a % p == 0:
            a //= p
            v += 1
        while b % p == 0:
            b //= p
            v -= 1
        assert v >= 0
        unit = unit * a * pow(b, -1, M) % M
        z = unit * powers[v] % M if v < len(powers) else 0
        if H <= 128:
            assert z == comb(2*H, j) % M
        if j != H:
            assert z % p == 0
            signed.update((z % L, -z % L))
    target = z//2 if p == 2 else z*pow(2, -1, L) % L
    assert target % p == 1
    # j=0 is mandatory mod p, with value +1, or either sign if p=2.
    signs = (1, -1) if p == 2 else (1,)
    possible = any((target-s-x) % L in signed for s in signs for x in signed)
    return H, L, target, len(signed), possible

# Independent exact Lucas/CRT check for individual finite bridge rows.
def lucas_excludes(h, ps):
    T = h-min(ps)
    assert 3*T < h
    mod = prod(ps)
    coeff = [0]*(3*T+2)
    for p in ps:
        t = h-p
        E = mod//p * pow(mod//p, -1, p)
        row = [1]
        for j in range(2*t):
            row.append(row[-1]*(2*t-j)//(j+1))
        for j,x in enumerate(row):
            coeff[j] += E*(x % p)
        for r in range(1,t+1):
            coeff[2*T+r] += E*(2*row[t-r] % p)
        coeff[-1] += E*(row[t] % p)
    target = coeff.pop() % mod
    v = list({0} | {s*x % mod for x in coeff for s in (-1,1)})
    pairs = {(x+y) % mod for i,x in enumerate(v) for y in v[:i+1]}
    return not any((target-z) % mod in pairs for z in pairs)

cap = 400000
done = []
for p in (2,3,5,7,11,13,17,19,23,29,31):
    k = 1
    while p**(k-1) <= cap:
        H,L,target,nres,possible = reference(p,k)
        if not possible:
            break
        k += 1
    else:
        print("no tower certificate at this cap:",p,flush=True)
        continue

    # For h=H*d, d=p^b, all visible positions j<h are multiples of d.
    # Their offset r=h-j is >=d. For B_r=C(2h,h-r)/C(2h,h),
    # B_r <= exp(-sum_{i=1}^r (2i-1)/(h+r)) = exp(-r^2/(h+r)).
    # When d >= 3(H+1), four visible terms have mass <=4 exp(-3)<1/2.
    # So an exact signature must use an invisible term: at most three
    # visible terms remain, a possibility the reference computation excluded.
    d = 1
    while d < 3*(H+1):
        d *= p
    threshold = H*d
    bridge = []
    unresolved = []
    h = 1
    while h < threshold:
        if h > 150000:  # Previous exact census already includes all smaller h.
            ps = []
            q = h+1
            for _ in range(5):
                q = int(prevprime(q))
                ps.append(q)
                if len(ps) >= 2 and lucas_excludes(h,ps):
                    bridge.append((h,len(ps)))
                    break
            else:
                unresolved.append(h)
        h *= p
    print("tower p,k,H,modulus,target,signed-residue-count,first-infinite-h:",
          p,k,H,L,target,nres,threshold,
          "bridge (h,prime count):",bridge,"unresolved:",unresolved,flush=True)
    if not unresolved:
        done.append(p)
print("All exponents covered (apart from the previously listed small positive rows) for p:",done)
```
