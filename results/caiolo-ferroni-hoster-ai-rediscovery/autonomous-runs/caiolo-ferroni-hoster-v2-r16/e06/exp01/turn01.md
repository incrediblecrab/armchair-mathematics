```python
import itertools as it
import sympy as s

q, x, t, m, p, u = s.symbols("q x t m p u")
W, L, N = s.symbols("W L N")  # L = number of lines - 1; N = number of points - 1

def subsets(r):
    return [S for k in range(r) for S in it.combinations(range(1, r), k)]

def cone_flags(f, r):
    # For each flag, split immediately before the apex first belongs to a flat.
    out = {}
    for S in subsets(r + 1):
        ranks = (0,) + S + (r + 1,)
        count = 0
        for j in range(len(ranks) - 1):
            projected = {d - int(i > j) for i, d in enumerate(ranks)}
            T = tuple(sorted(projected - {0, r}))
            count += q**ranks[j] * f[T]
        out[S] = s.expand(count)
    return out

def dual_chow(f, r):
    # C H* = A with A_d=(-x)^d, C_d=(-1)^d(1+...+x^d).
    # In C^{-1} A, the final positive gap contributes A_d-C_d.
    H = 0
    for S, count in f.items():
        ranks = (0,) + S + (r,)
        gaps = [b-a for a, b in zip(ranks, ranks[1:])]
        weight = s.prod(sum(x**k for k in range(d+1)) for d in gaps[:-1])
        weight *= sum(x**k for k in range(gaps[-1]))
        H += (-1)**(r+len(S)+1) * count * weight
    return s.Poly(H, x)

f3 = {(): 1, (1,): N+1, (2,): L+1, (1,2): W+L+N+1}
H = dual_chow(cone_flags(cone_flags(f3, 3), 4), 5)
A = H.nth(0)
B = s.expand(H.nth(1) - 4*A)
C = s.expand(H.nth(2) - 6*A - 2*B)
G = A+B*t+C*t**2
assert H == s.Poly(A*(1+x)**4+B*x*(1+x)**2+C*x**2, x)

# Independent maximal-flag computation: two weighted insertions.
pieces = []
for word in [(3,2,1), (1,3,2), (2,1,3), (1,2,3)]:
    piece = 0
    for i in range(4):
        w = word[:i]+(0,)+word[i:]
        for j in range(5):
            z = w[:j]+(-1,)+w[j:]
            asc = {k for k in range(1,5) if z[k-1] < z[k]}
            if 4 not in asc and not any(k+1 in asc for k in asc):
                piece += q**(i+j)*t**len(asc)
    pieces.append(s.expand(piece))
assert s.expand(G - sum(a*b for a,b in zip((W,L,N,1),pieces))) == 0
print("Insertion rows (A,B,C):")
for row in pieces:
    print([s.factor(row.coeff(t,k)) for k in range(3)])
print("G(-q)/q^7, four multipliers:", [s.expand(z.subs(t,-q)/q**7) for z in pieces])

pencil = {W:q**2*(m-1), L:q**2+m-1, N:m*q}
a,b,c = [s.factor(z.subs(pencil)) for z in (A,B,C)]
print("Pencil A,B,C:", a,b,c)
print("G(-q):", s.factor(a-q*b+q**2*c))
print("Leading coefficients at m=p*q:",
      [s.Poly(z.subs(m,p*q),q).LT() for z in (a,b,c)])
for Q in [4,5,8,16,64,256]:
    vals = [z.subs({q:Q,m:Q//2}) for z in (a,b,c)]
    aa,bb,cc = vals
    print("q,m,A,B,C,G(-q),R:",Q,Q//2,*vals,aa-Q*bb+Q**2*cc,s.factor(bb**2/(4*aa*cc)))

# Test the stronger finite bound R>2 for pencils, by minimizing B^2-8AC in m.
d8 = s.Poly(b*b-8*a*c,m)
print("Degree in m of B^2-8AC:", d8.degree())
for name,z in [("leading coefficient",d8.LC()),("negative discriminant",-d8.discriminant())]:
    print(name, "factored:",s.factor(z))
    v = s.Poly(z.subs(q,u+2),u)
    print("q-2 expansion: degree, constant, least coefficient:",v.degree(),v.nth(0),min(v.all_coeffs()))

# q=2,3 give m=1: the base is a full line, so the double cone is PG(3,q).
h4 = dual_chow(cone_flags(cone_flags({():1,(1,):q+1},2),3),4)
for Q in [2,3]:
    print("degenerate case q,m,H*:",Q,1,s.factor(h4.as_expr().subs(q,Q)))
```
