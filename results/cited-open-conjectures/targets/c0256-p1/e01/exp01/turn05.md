```python
from functools import cache

def bits(p):
    while p:
        b = p & -p
        yield b.bit_length() - 1
        p ^= b

def C(A, m):
    AA = A | (A << m)
    ans = 0
    for z in bits(A):
        D = A & (AA >> z)
        DD = D | (D << m)
        for u in bits(D):
            ans += (D & (DD >> u)).bit_count()
    return ans

# Certify a necessary subgroup bound for the unrestricted 256 search.
# The subgroup of multiples of 4 is Z/64; its own multiples of 4 are Z/16.
mx16 = max(A.bit_count() for A in range(0, 1 << 16, 2) if C(A, 16) == 0)
print("exact Z/16 maximum from all zero-free masks:", mx16, flush=True)

@cache
def double_free_tail(s, cap):
    # Current 2-adic layer has s points; doubling onto the next layer is 2:1.
    # The last layer has one nonzero point, and 0 is forbidden.
    if s == 1:
        return min(1, cap)
    return max(j + double_free_tail(s//2, (s-j)//2)
               for j in range(min(s, cap)+1))

def certify(m, core_cap):
    k = 5*m//8 + 1
    # a=#odds, b=#(2 mod 4), c=#multiples of 4, a+b+c=k.
    # Summing the repeated-generator cube exclusions {r,2r,3r} over odd r
    # gives 2a+2b <= m. If a>3m/8, any x,y,x+y in the core extend to a
    # cube by some odd z (four translates of the odd holes cannot cover).
    # Thus the core is sum-free and c<=m/8 in that case.
    dense1 = m//2 + m//8
    # If a>m/3, no even x,2x can both be present: three translates of
    # the odd holes cannot cover all odd z in (z,z+x,z+2x).
    dense2 = max(a + double_free_tail(m//4, m//2-a)
                 for a in range(m//3+1, 3*m//8+1))
    print("m", m, "k", k, "large-odd upper bounds", dense1, dense2)
    assert max(dense1, dense2) < k

    # Remaining profiles: no density assumption beyond the cases just proved.
    profiles = [(a,b,k-a-b) for a in range(m//3+1)
                for b in range(m//4+1) if 0 <= k-a-b <= core_cap
                and a+b <= m//2]
    amax = max(a for a,b,c in profiles)
    bmin = min(b for a,b,c in profiles)
    # T={odd t: t and 2t selected}; preimage of the b points has size 2b.
    tmin = min(a+2*b-m//2 for a,b,c in profiles)
    holes = max(m//2-(k-a) for a,b,c in profiles)
    assert tmin > 0
    print("profiles", len(profiles), "a_max", amax, "b_min", bmin,
          "|T| lower bound", tmin, "even holes upper bound", holes)

    # For every t in T, each triple (i,i+t,i+2t) contains at most 2
    # selections. Its deficit from 2, summed over all i, is 2m-3k.
    # If i is selected and i+3t isn't, the triple starting at i+t has
    # positive deficit. Thus d(3t) <= 2m-3k for d(s)=|A \ (A-s)|.
    # d is symmetric and subadditive. Put U = {+3t,-3t : t in T}.
    # For s in U+U, |D_s|=k-d(s) is therefore at least dmin.
    dmin = k-2*(2*m-3*k)
    assert dmin > amax
    divisors = [1 << i for i in range(m.bit_length())]

    # Kneser's addition theorem: for H=Stab(X+X), h=|H| and j the
    # number of H-cosets meeting X, |X+X| >= (2j-1)h.
    # If s is selected, D_s is sum-free by the seven subset sums.
    # Thus |D_s+D_s| <= m-dmin. Enumerate every possible (h,j).
    possD = [(h,j) for h in divisors for j in range(1,m//h+1)
             if j*h >= dmin and (2*j-1)*h <= m-dmin]
    print("D_s lower bound", dmin, "sum-free Kneser possibilities", possD)
    assert possD == [(m//2, 1)]
    # Then D_s is in one parity coset and D_s+D_s is the even subgroup
    # (nonempty, even, H-periodic). Sum-freeness makes D_s all odd,
    # contradicting |D_s|>a_max. Hence U+U consists entirely of even holes.

    # 3 is a unit; U is a symmetric set of >=tmin odd points. Apply
    # Kneser to X=U, with |U+U| bounded by the number of even holes.
    hs = [h for h in divisors if (2*((tmin+h-1)//h)-1)*h <= holes]
    print("possible stabilizer orders for U+U:", hs)
    survivors = []
    for h in hs:
        q = m//h
        # Choose u in U and dilate by its odd inverse: now +/-1 in U.
        # Full H-cosets at residues +/-2 mod q are in U+U, hence absent.
        # Dilation preserves the layer 2 mod 4 and its size b.
        forced = [r for r in range(2,m,4) if r%q in {2%q, (-2)%q}]
        cap_b = m//4 - len(forced)
        print(" h", h, "quotient order", q, "forced holes in layer 2 mod 4",
              len(forced), "b upper bound", cap_b, "vs required", bmin)
        if cap_b >= bmin:
            survivors.append(h)
    print("surviving stabilizer orders:", survivors, flush=True)
    assert not survivors
    # This excludes size k, and hence larger sets by deletion.
    return k-1

mx64 = certify(64, mx16)
mx256 = certify(256, mx64)
for m, upper in [(64,mx64),(256,mx256)]:
    A = sum(1 << r for r in range(m) if r%2 or r%8 == 4)
    cnt = C(A,m)
    print("m",m,"certified upper",upper,"attained size",A.bit_count(),
          "exact ordered C",cnt,"mask",hex(A),flush=True)
    assert A.bit_count() == upper and cnt == 0
```
