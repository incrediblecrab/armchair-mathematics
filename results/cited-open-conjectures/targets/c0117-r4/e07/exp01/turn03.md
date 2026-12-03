```python
from math import factorial, comb, prod
import sympy as sp

N = 38
H = [[0] * (N + 3) for _ in range(N + 2)]
H[0][0] = 1
old, cur = {}, {(): 1}
short_checks = middle_pairs = 0
small_middle = []
extra_ties = []

for s in range(N + 1):
    nxt = {}
    for p, f in cur.items():
        for r in range(len(p) + 1):
            if r == len(p):
                q = p + (1,)
            elif r == 0 or p[r-1] > p[r]:
                q = p[:r] + (p[r]+1,) + p[r+1:]
            else:
                continue
            nxt[q] = nxt.get(q, 0) + f
    for p, f in nxt.items():
        H[s+1][p[0]] += f*f
    assert sum(H[s+1]) == factorial(s+1)
    assert sum(H[s+1][:3]) == comb(2*s+2, s+1)//(s+2)

    mass = [0] * (N+3)
    for p, f in cur.items():
        if not p:
            continue
        j = p[0]
        fp = nxt[(j+1,) + p[1:]]
        rem = len(p) == 1 or j > p[1]
        w = s*old[(() if j == 1 else (j-1,) + p[1:])] if rem else 0
        g = (s+1)*f - fp + (w-f if rem else 0)
        mass[j] += f*g

        # The column heights majorize their constant average s/j.
        # Applying concavity of log(h/(h+1)) to first-row hooks gives
        # fp / ((s+1)f) <= s/(s+j^2). Apply the same to the predecessor.
        assert (s+j*j)*fp <= s*(s+1)*f
        if rem:
            assert (s-1)*(w-f) >= (j-1)**2*f

        if s < 2*j:
            # At size j+r the balanced columns are the two-row shape (j,r).
            # It maximizes the extension ratio both here and at the predecessor.
            r = s-j
            d = j-r
            assert rem
            assert (j+2)*(d+1)*fp <= (s+1)*(d+2)*f
            assert (d+1)*w >= d*(j+1)*f
            assert ((j+2)*(d+1)*(g-(2*j-1)*f)
                    >= r*((j+1)*d-3)*f >= 0)
            short_checks += 1
        elif j >= 2 and s*(j-1) >= 2*j*j:
            assert (s+1)*j*j >= (2*j-1)*(s+j*j)
            assert g >= (2*j-1)*f
        elif j >= 11:
            # Only s=2j,2j+1,2j+2 remain. Every shape has deficit <2f;
            # removable shapes have surplus >2f. Pair each nonremovable
            # shape injectively with one removable shape of no smaller dimension.
            d = s-2*j
            assert 0 <= d <= 2 and (s+1)*f-fp > (2*j-3)*f
            if rem:
                assert w-f >= 4*f and g > (2*j+1)*f
            else:
                tau = (j,j-1) + p[2:]
                rho = tau + (1,)
                ft = old[tau]
                # Row 2 has j-1-d or more unaffected rightmost hooks,
                # and the old hook above the added (2,j) cell is 1.
                assert 2*(j-d)*f <= s*ft
                # A bottom-row extension changes at most four column hooks.
                assert 5*cur[rho] >= s*ft
                assert cur[rho] >= f and rho[1] < j
                middle_pairs += 1

    for j in range(1, s+1):
        Q = H[s+1][j]-H[s][j-1]
        margin = Q-(2*j-1)*H[s][j]
        assert Q == mass[j] and margin >= 0
        if 2 <= j <= 10 and s >= 2*j and s*(j-1) < 2*j*j:
            small_middle.append((s,j,margin))
        if j >= 2 and s != j and margin == 0:
            extra_ties.append((s,j))
    old, cur = cur, nxt

print("Sharp shifted-growth check: full RSK rows through", N+1,
      "; short-shape checks", short_checks, "; middle shape pairs", middle_pairs)
print("Finite middle exceptions j=2..10: count, least margin (s,j,margin):",
      len(small_middle), min(small_middle, key=lambda a:a[2]))
print("Growth ties at j>=2 other than s=j:", extra_ties)

def coeff(a,b,t):
    return sum(H[a][i]*H[b][t-i]
               for i in range(max(1,t-b), min(a,t-1)+1))

for offset in (0,1):
    tested = bad = negD = ties = 0
    first = None
    for m in range(2,N+1):
        t = 2*m-2-offset
        if t < 2:
            continue
        for n in range(m,N+1):
            A, B = coeff(m-1,n+1,t), coeff(m,n,t)
            Es = [(i,t-i,
                   H[m-1][i]*(H[n+1][t-i]-H[n][t-i-1])
                   -(H[m][i]-H[m-1][i-1])*H[n][t-i])
                  for i in range(max(1,t-n),min(m-1,t-1)+1)]
            assert sum(e for i,j,e in Es) == A-B
            failed = [(i,j,e) for i,j,e in Es if e<0]
            tested += 1
            bad += bool(failed)
            negD += A<B
            ties += A==B
            if failed and first is None:
                first = (m,n,t,Es,A,B)
    print("t=2m-2 minus", offset, ": tested, bad split, negative D, ties, first:",
          tested,bad,negD,ties,first)

# On the diagonal one degree below, compare the problematic split to the
# full coefficient as explicit polynomials, not just numerical samples.
z, u = sp.symbols("z u")
tails = [[((),1)], [((1,),1)], [((2,),1),((1,1),1)],
         [((3,),1),((2,1),2),((1,1,1),1)]]
G = []
for k, parts in enumerate(tails):
    G.append(sp.expand(sum(
        (sp.Rational(f,factorial(k)) *
         prod(z-k+a-(p[a-1] if a<=len(p) else 0)
              for a in range(1,k+1)))**2 for p,f in parts)))
def T(a,b):
    return sum(G[k].subs(z,a)*G[3-k].subs(z,b) for k in range(4))

m = u+6
E = sp.expand(G[3].subs(z,m+1)-G[3].subs(z,m)-(2*m-3)*G[2].subs(z,m))
D = sp.expand(T(m-1,m+1)-T(m,m))
for v in range(6,N+1):
    assert E.subs(u,v-6) == H[v+1][v-2]-H[v][v-3]-(2*v-3)*H[v][v-2]
    assert D.subs(u,v-6) == coeff(v-1,v+1,2*v-3)-coeff(v,v,2*v-3)
print("m=n=u+6, t=2m-3, split (m-1,m-2): E =", E)
print("Same family, full D =", D)
print("m=3,4,5 boundary cases (m,E,A,B):",
      [(v,H[v+1][v-2]-H[v][v-3]-(2*v-3)*H[v][v-2],
        coeff(v-1,v+1,2*v-3),coeff(v,v,2*v-3)) for v in (3,4,5)])
```
