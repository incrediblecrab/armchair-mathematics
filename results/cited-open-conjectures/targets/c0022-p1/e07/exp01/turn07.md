```python
import sympy as s
from itertools import combinations

# Close the irrational-beta gap in the bipartite test. Use Suzuki's
# multiple-Q-order theorem only in the following form: for d>=5 and
# first multiplicity >2, a second Q-order that keeps the original last
# idempotent last must start E0,E_(d-1). In Suzuki's list, type I ends
# at E1, types II,III,V start E0,Ed, and type IV starts E0,E_(d-1).
# The multiplicity-two exception here would embed the graph on a circle
# with at most two neighbors per vertex; cycles have beta<=2.
#
# The Q-order starting at theta1 is decreasing adjacency order: the
# dual tridiagonal matrix has strictly decreasing eigenvalues m1*u_i,
# hence by first-difference Perron its eigenvector at i=1 has strictly
# decreasing entries, proportional to the adjacency eigenvalues.
# In a bipartite graph Ed therefore belongs to -k and is rational.
# Any Galois automorphism moving beta must move E1 (beta is recovered
# from its cosines), fixes Ed, and takes the Q-path to another Q-path.
# Consequently E_(d-1), at -theta1, must also be a Q-generator.

q,z,w = s.symbols("q z w", positive=True)
u1 = (z-q**2)/(q*(z-1))
scale = (1-u1)/(q-1)
C = s.factor(1-scale*((1-w)*q-w))
L = s.factor(scale*(1-w)*q)
G = s.factor(-scale*w)
print("u_i=C+L*q^(-i)+G*q^i; C,L,G =",C,L,G)
assert s.factor(C+L+G-1)==0 and s.factor(C+L/q+G*q-u1)==0

# Bipartiteness gives the -theta1 cosine sequence f_i=(-1)^i*u_i.
# Its differences are a three-exponential sum. Five gaps suffice to
# detect rank three, whereas every Q-generator must have rank <=2.
roots = [-s.Integer(1),-1/q,-q]
weights = [2*C,(1+1/q)*L,(1+q)*G]
V = s.Matrix([[r**i for r in roots] for i in range(3)])
hankel_det = s.factor(V.det()**2*s.prod(weights))
print("three-gap Hankel determinant at -theta1:",hankel_det)
assert s.factor(hankel_det/(C*L*G) -
                2*(q-1)**6*(q+1)**4/q**5)==0
for i in range(5):
    u = lambda j: C+L/q**j+G*q**j
    assert s.factor((-1)**i*(u(i)+u(i+1)) -
                    sum(t*r**i for t,r in zip(weights,roots)))==0
print("Q-order obstruction: determinant vanishes iff C*L*G=0 for q>1")

# Strict failure requires w>0: at w=0 the scores increase, and the
# penultimate failure margin increases in w. Local PSD gives
# w<=q/(q+z)<1. Thus neither L nor G can vanish, and C must vanish.
ws = s.solve(C,w)[0]
assert s.factor(ws-q/(q+z))==0
T = s.symbols("T",positive=True)
profile = s.factor((C+L/T+G*T).subs(w,ws))
print("forced w, profile(t=q^i), u_d:",ws,profile,s.factor(profile.subs(T,z)))
assert s.factor(profile-(z/T-T)/(z-1))==0
# u_d=-1 and injectivity give exactly one antipode per vertex. Turn
# 2's nonintegral common-neighbor count rules this out for every d>=6;
# d=5 cannot fail even at the symmetric upper bound (turn 1).

# Exact realized control: bipartite Sylvester Hadamard graph of order
# parameter k=32. Its conjugate radicals exchange E1 and E3. Verify
# both full Schur paths, not just the Leonard difference recurrence.
k=32
h=s.sqrt(k)
shell=[1,k,2*(k-1),k,1]
rows=[[1,1,1,1,1], [1,1/h,0,-1/h,-1],
      [1,0,-s.Rational(1,k-1),0,1], [1,-1/h,0,1/h,-1],
      [1,-1,1,-1,1]]
for j,order in [(1,[0,1,2,3,4]),(3,[0,3,2,1,4])]:
    edges=set()
    for b,c in combinations(range(5),2):
        v=s.simplify(sum(n*x*y*t for n,x,y,t in
                         zip(shell,rows[j],rows[b],rows[c])))
        assert v>=0
        if v: edges.add((b,c))
    assert edges=={tuple(sorted(pair)) for pair in zip(order,order[1:])}
    gaps=[x-y for x,y in zip(rows[j],rows[j][1:])]
    beta=s.simplify((gaps[0]+gaps[2])/gaps[1])
    print("Hadamard k=32: Q-order",order,"first adjacency eigenvalue",
          (h if j==1 else -h),"beta",beta)
print("Bipartite Q-first branch: irrational beta cannot supply a strict hit either.")
```
