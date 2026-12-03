```python
import sympy as S
import networkx as nx

p, t, u = S.symbols("p t u", nonnegative=True)
R = S.Rational
A = p*p + 10*p + 18
B = A.subs(p, p+1)
C = 2*p + R(19,4)
# Interior scalar: A > C*(1+sqrt(B)*(9/20+11/(10*A))).
L = S.expand(80*A*(A-C))
H = S.expand(4*C*(9*A+22))
P = S.Poly(L**2-B*H**2, p)
print("interior L:", L, "squared difference coefficients:", P.all_coeffs())

den = R(9,20)+1/t+R(11,10)/t**2
T = S.expand(120*t**2*(t-(2*t-R(17,6))*den))
print("terminal:", T, "at 4:", T.subs(t,4), "at 5+u:", S.expand(T.subs(t,5+u)))

# In the fold seed a constant c is allowed if
# c**2*(s0/k)**2 <= 4*(c-2). Use rational upper bounds for s0/k.
for k, c, b in [(2,R(33,4),R(29,48)), (3,R(17,2),R(4,7))]:
    print("seed k >=", k, "s0/k bound slack:", S.simplify(b-(k-1+S.sqrt(2))/(2*k)),
          "discriminant slack:", 4*(c-2)-c*c*b*b,
          "D2/lambda lower bound:", c*c/4)

D = S.symbols("D", positive=True)
print("neighbor-charge scalar slack:",
      S.factor((20*D-42)/9*(R(9,20)+R(11,10)/D)-D))

# Strictly interior cut j=2, i=4, h=5. Make the geodesic predecessor
# high-degree via vertices in the ball, not via vertices beyond the cut.
G = nx.path_graph(6)
for U, a, b in [(range(6,11),0,1), (range(11,16),3,4)]:
    G.add_edges_from(nx.complete_graph(U).edges)
    G.add_edges_from((z,a) for z in U)
    G.add_edges_from((z,b) for z in U)
dist = nx.single_source_shortest_path_length(G,0)
outside = [(a,b) for a,b in G.edges if max(dist[a],dist[b])>4]
tw = S.simplify(sum(2/S.sqrt(G.degree[a]*G.degree[b]) for a,b in outside))
print("cap k,h,min off-path degree:", G.degree[0],max(dist.values()),min(G.degree[z] for z in range(6,16)))
print("outside edges:", outside, "2W_out:", tw,
      "raw tail required for stated interior budget:", S.sqrt(2))

# Check the simple-fold loss allocation, including same-layer edges that
# coalesce. b neighbors are shared, c are outside the identified set.
b,c=S.symbols("b c", nonnegative=True)
d,q=b+c+1,b+2*c
print("fold loss allocation minus (d-2)/4:",
      S.factor(c*(1-d/q)/2+b*(1-d/(2*q))/2-(d-2)/4))
```
