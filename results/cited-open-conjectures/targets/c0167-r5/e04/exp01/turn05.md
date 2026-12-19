```python
from itertools import combinations_with_replacement, permutations
from functools import lru_cache
import sympy as sp

# Which locked patterns can NEVER be removed by the lambda_3 test,
# even with arbitrarily many twins? Grow all occupied cells together;
# these profiles contain every finite multiplicity assignment eventually.
edges = ((0, 1), (0, 2), (1, 2))
ij = ((0, 0), (1, 1), (2, 2)) + edges
even = sum(1 << m for m in range(8) if m.bit_count() % 2 == 0)
locked = [s for s in range(1, 256)
          if (s & even) != even and (s & (255 ^ even)) != (255 ^ even)]
ms = {s: [m for m in range(8) if s >> m & 1] for s in locked}
cols = {s: tuple(sum(m >> i & 1 for m in ms[s]) for i in range(3)) for s in locked}
gram = {s: tuple(sum((m >> i & 1)*(m >> j & 1) for m in ms[s]) for i,j in ij)
        for s in locked}
def outer(a):
    return tuple(a[i]*a[j] for i,j in ij)
ss = {s: outer(cols[s]) for s in locked}
un = {s: sum(1 << i for i in range(3) if cols[s][i]) for s in locked}

@lru_cache(None)
def connected(a,b,J):
    adj = [a<<2,b<<2]+[(a>>i&1)+2*(b>>i&1) for i in range(3)]
    for k,(i,j) in enumerate(edges):
        if J >> k & 1:
            adj[2+i] |= 1 << (2+j)
            adj[2+j] |= 1 << (2+i)
    v = 1
    while True:
        t = v
        for i in range(5):
            if v >> i & 1:
                t |= adj[i]
        if v == t:
            return v == 31
        v = t

def orbit_maps(J):
    ed = {e for k,e in enumerate(edges) if J>>k&1}
    out = []
    for p in permutations(range(3)):
        if {tuple(sorted((p[i],p[j]))) for i,j in ed} == ed:
            f = [sum(1<<p[i] for i in range(3) if m>>i&1) for m in range(8)]
            out.append({s:sum(1<<f[m] for m in ms[s]) for s in locked})
    return out

def det(M):
    a,b,c,d,e,f = M
    return a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d

def negative(M,strict):
    a,b,c,d,e,f = M
    if strict:
        return a < 0 and a*b>d*d and det(M)<0
    return (max(a,b,c)<=0 and min(a*b-d*d,a*c-e*e,b*c-f*f)>=0 and det(M)<=0)

def show(S):
    return " ".join(f"{s:02x}:{z:02x}" for s,z in sorted(S))

for J in (0,1,3,7):
    maps = orbit_maps(J)
    port = (0,0,0)+tuple(J>>k&1 for k in range(3))
    live = {(s,z) for s,z in combinations_with_replacement(locked,2)
            if connected(un[s],un[z],J) and
            not any((min(f[s],f[z]),max(f[s],f[z])) < (s,z) for f in maps)}
    terminal, exceptional = set(), set()
    for s,z in live:
        if len(ms[s]) != 1 or len(ms[z]) != 1:
            continue
        e,f = ms[s][0],ms[z][0]
        # With one mask on each side, the limiting port Schur complement
        # at x=1 is J-ee'-ff', with e,f interpreted as bit vectors.
        if negative(tuple(j-x-y for j,x,y in zip(port,ss[s],ss[z])),False):
            terminal.add((s,z))
        # Unit-support graphs of the form U joined to B+C (all three cliques).
        predicted = sum(1<<k for k,(i,j) in enumerate(edges)
                        if ((e>>i & e>>j) | (f>>i & f>>j)) & 1)
        if e|f == 7 and e&f and predicted == J:
            exceptional.add((s,z))

    print("join",J,"unit motif-free patterns:",show(exceptional))
    for c in range(3,257):
        keep = set()
        for s,z in live:
            a,b = c*len(ms[s])-2,c*len(ms[z])-2
            # q,p>2 give two positive clique pivots. lambda_3<1 iff
            # this integer multiple of the remaining 3x3 block is negative definite.
            W = tuple(c*((c*(g+k)+2*j)*a*b - c*c*(v*b+w*a))-2*a*b*(i<3)
                      for i,(g,k,j,v,w) in enumerate(zip(gram[s],gram[z],port,ss[s],ss[z])))
            if negative(W,True):
                keep.add((s,z))
        assert terminal <= keep
        transient = keep-terminal
        print(" common multiplicity",c,"surviving orbits",len(keep),
              "not certified permanent",len(transient))
        if not transient:
            print(" permanent survivors:",show(terminal))
            if c>3:
                print(" last transient example:",show([min(live-keep)]))
            break
        live = keep
    else:
        print(" cutoff not reached; first transient",show([min(transient)]))

# Exact certificate ingredients for the four motif-free support orbits.
# Other multiplicities either keep this quotient or introduce an induced
# C4 (two copies of a universal port) or claw (two copies of a side port).
u,b,d,x = sp.symbols("u b d x")
Q = sp.Matrix([[b,0,u],[0,d,u],[b,d,u]]) # A+I on B,C,U
print("motif-free shifted quotient charpoly:",Q.charpoly(x).as_expr().expand())
print("motif-free shifted quotient determinant:",Q.det().factor())
r = sp.sqrt(2)
phi = (1+sp.sqrt(5))/2
print("P4 negative eigenvalue contribution:",sp.simplify((-phi)*(1-phi)))
print("motif-free lower bound for m-L(t+1):",
      sp.simplify(((-r)*(1-r)-sp.Rational(1,4))/2))
```
