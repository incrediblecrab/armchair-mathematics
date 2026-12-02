```python
from collections import Counter, deque
from functools import cache

# Test the same 33 jointly hidden pairs against tops of *unbounded* length.
# Read a candidate top word from right to left, stripping right descents
# from each of the three targets P=rsx, Q=srx, Z=rsrx simultaneously.
C = ((2,-1,-2), (-1,2,-1), (-2,-1,2))
E = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))
S = tuple(tuple(tuple(E[j][k] - (k == i)*C[i][j] for k in range(3))
                for j in range(3)) for i in range(3))

def act(A,v):
    return tuple(sum(A[j][i]*v[j] for j in range(3)) for i in range(3))

@cache
def mul(A,B):
    return tuple(act(A,v) for v in B)

def prod(p):
    A = E
    for j in p:
        A = mul(A,S[j])
    return A

def neg(v):
    assert any(v) and (max(v) <= 0 or min(v) >= 0)
    return max(v) <= 0

def maximal(A):
    return neg(A[0]) and neg(A[1])

@cache
def word(A):
    if A == E:
        return ()
    j = next(j for j in range(3) if neg(A[j]))
    return word(mul(A,S[j])) + (j,)

def show(A):
    return ''.join('abc'[j] for j in word(A)) or 'e'

@cache
def strip(A,j):
    return mul(A,S[j]) if neg(A[j]) else A

def residual(A,p):
    for j in reversed(p):
        A = strip(A,j)
    return A

def leq(A,B):
    return residual(A,word(B)) == E

def demazure(p):
    A = E
    for j in p:
        if not neg(A[j]):
            A = mul(A,S[j])
    return A

Jlong = (0,1,0)
def maximalize(A):
    return demazure(word(A) + Jlong)

ball = {E}
for k in range(7):
    ball |= {mul(A,s) for A in ball for s in S}
starts = sorted((X for X in ball if maximal(X)), key=word)
standards = {frozenset(E[:2]), frozenset(E[1:])}
groups = {}
for G in sorted(ball,key=word):
    if len(word(G)) > 4:
        continue
    Gi = prod(word(G)[::-1])
    for i,j in ((0,1),(1,2)):
        roots = (G[i],G[j])
        key = frozenset(roots)
        if any(neg(v) for v in roots) or key in standards or key in groups:
            continue
        groups[key] = (G,(i,j),roots,mul(mul(G,S[i]),Gi),mul(mul(G,S[j]),Gi))

def search(P,Q,Z,suffix):
    # Every word represents its Demazure product for subword testing.
    # Appending aba makes that product J-maximal and reaches every such top.
    # After Z is exhausted no continuation can exclude it.
    start = tuple(residual(A,suffix) for A in (P,Q,Z))
    todo = deque([(start,())])
    seen = {start}
    while todo:
        (p,q,z),prefix = todo.popleft()
        if z == E:
            continue
        if p == q == E:
            W = demazure(prefix + suffix)
            assert leq(P,W) and leq(Q,W) and not leq(Z,W)
            assert not suffix or maximal(W)
            return W, len(seen)
        for j in range(3):
            new = (strip(p,j),strip(q,j),strip(z,j))
            if new not in seen:
                seen.add(new)
                todo.append((new,(j,)+prefix))
    return None, len(seen)

stats, sizes = Counter(), Counter()
examples = {}
for G,ij,roots,R,T in groups.values():
    for X in starts:
        Xi = prod(word(X)[::-1])
        if any(neg(act(Xi,v)) for v in roots):
            continue
        U,V = mul(R,X),mul(T,X)
        if maximal(U) or maximal(V):
            continue
        P,Q = mul(R,V),mul(T,U)
        Z = mul(R,Q)
        assert Z == mul(T,P)
        W0,n0 = search(P,Q,Z,())
        WJ,nJ = search(P,Q,Z,Jlong)
        individually_forced = leq(Z,maximalize(P)) or leq(Z,maximalize(Q))
        assert not individually_forced or WJ is None
        tag = (W0 is not None, individually_forced, WJ is not None)
        stats[tag] += 1
        sizes['unrestricted_states'] += n0
        sizes['maximal_states'] += nJ
        sizes['largest_maximal_search'] = max(sizes['largest_maximal_search'],nJ)
        if tag not in examples or WJ is not None:
            row = dict(g=show(G),source=''.join('abc'[j] for j in ij),
                       r=show(R),s=show(T),x=show(X),rx=show(U),sx=show(V),
                       P=show(P),Q=show(Q),Z=show(Z),
                       Pmax=show(maximalize(P)),Qmax=show(maximalize(Q)),
                       unrestricted_top=None if W0 is None else show(W0),
                       maximal_top=None if WJ is None else show(WJ))
            examples.setdefault(tag,[]).append(row)

assert len(starts) == 12 and len(groups) == 22 and sum(stats.values()) == 33
print("Counts keyed by (unrestricted five-point top exists, one J-maximalized layer-two endpoint already dominates Z, J-maximal five-point top exists):")
print(sorted(stats.items()))
print("Residual-state counts:", dict(sizes))
for tag,rows in examples.items():
    print(tag, rows)
```
