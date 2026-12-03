```python
import itertools
import networkx as nx
import sympy as s

t, x = s.symbols("t x", real=True)
z = s.symbols("z", nonzero=True)
a = s.symbols("a0:5", positive=True)  # cell sizes are a_i^2
W = sum(v**2 for v in a)

# Five residue classes on the square of C_(5t); d is the unique
# displacement in {-2,-1,0,1,2} from type i to type j modulo 5.
def entry(i, j):
    d = (j - i + 2) % 5 - 2
    return a[i] * a[j] * z**((i + d - j) // 5)

H = s.Matrix(5, 5, entry)
assert H.T == H.subs(z, 1/z)
assert H.subs(z, 1) == s.Matrix(a) * s.Matrix(a).T
assert s.expand(H.trace() - W) == 0
assert s.expand((H*H).trace() - W**2) == 0
print("Five-cell trace and squared Frobenius norm: W, W^2")
print("Necessary polynomial <= 0 for x=sqrt(N)/W:",
      s.factor((1+x)**2 - 4*(1-x**2)))

R = s.Rational
for name, c, e in [("five", R(2,3), R(9,25)),
                   ("binary", R(3,4), R(1,4))]:
    print(name, "normalized squared gap lower bound:",
          s.factor((t-c)**2 - (t-1)**2 - e*(t-1)))

k = s.symbols("k", integer=True, nonnegative=True)
for T in (2+3*k, 3+3*k, 4+3*k):
    print("t =", T, ": 2 floor(5t/3) - 3t =", s.expand(2*s.floor(5*T/3)-3*T))
for T in (2+2*k, 3+2*k):
    print("t =", T, ": 3 floor(3t/2) - 4t =", s.expand(3*s.floor(3*T/2)-4*T))

def binary_graph(T, shifts):
    p, q = len(shifts), len(shifts[0])
    F = nx.Graph()
    F.add_nodes_from(itertools.product(range(p+q), range(T)))
    for i, j in itertools.combinations(range(p+q), 2):
        d = shifts[i][j-p] if i < p <= j else 0
        for h in range(T):
            F.add_edge((i,h), (j,(h+d) % T))
    return nx.complement(F)

def certificate(name, G):
    V = list(G)
    A = s.Matrix(len(V), len(V), lambda i,j: int(G.has_edge(V[i], V[j])))
    ev = A.eigenvals()
    assert all(v.is_positive is not None for v in ev)
    sp = s.simplify(sum(m*v**2 for v,m in ev.items() if v.is_positive))
    omega = max(map(len, nx.find_cliques(G)))
    rhs2 = (len(V)*(1-R(1,omega)))**2
    print(name, ": n =", len(V), "omega =", omega, "spectrum =", ev,
          "s+ =", sp, "squared RHS =", rhs2, "gap =", s.expand(rhs2-sp))

certificate("five, t=2, unit cells", nx.complement(nx.power(nx.cycle_graph(10), 2)))
certificate("binary, t=2, shifts=[0,1]", binary_graph(2, [[0,1]]))
certificate("binary, t=3, constant 2-by-2 shift", binary_graph(3, [[1,1],[1,1]]))
```
