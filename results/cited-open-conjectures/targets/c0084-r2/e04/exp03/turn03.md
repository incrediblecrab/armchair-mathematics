```python
from collections import Counter
from functools import cache

# Same five-point test, extending |g| to 9 and |x| to 12.
# The residual search imposes no length bound on w.
C = ((2,-1,-2), (-1,2,-1), (-2,-1,2))
E = (1,0,0,0,1,0,0,0,1)
S = tuple(tuple(int(i == k) - int(i == j)*C[j][k]
                for i in range(3) for k in range(3)) for j in range(3))

def mul(A,B):
    a,b,c,d,e,f,g,h,i = A
    j,k,l,m,n,o,p,q,r = B
    return (a*j+b*m+c*p, a*k+b*n+c*q, a*l+b*o+c*r,
            d*j+e*m+f*p, d*k+e*n+f*q, d*l+e*o+f*r,
            g*j+h*m+i*p, g*k+h*n+i*q, g*l+h*o+i*r)

def col(A,j):
    return A[j::3]

def neg(A,j):
    return A[j]+A[3+j]+A[6+j] < 0

def maximal(A):
    return neg(A,0) and neg(A,1)

def prod(p):
    A = E
    for j in p:
        A = mul(A,S[j])
    return A

def reduced(A):
    p = []
    while A != E:
        j = next(j for j in range(3) if neg(A,j))
        p.append(j)
        A = mul(A,S[j])
    return tuple(reversed(p))

def dem(p):
    A = E
    for j in p:
        if not neg(A,j):
            A = mul(A,S[j])
    return A

def text(p):
    return ''.join('abc'[j] for j in p) or 'e'

word = {E:()}
layer = [E]
for k in range(12):
    more = []
    for A in layer:
        for j in range(3):
            B = mul(A,S[j])
            if B not in word:
                more.append(B)
                word[B] = word[A]+(j,)
    layer = more
starts = [(X, tuple(sum(col(prod(p[::-1]),j)) for j in range(3)))
          for X,p in word.items() if maximal(X)]
standards = {frozenset((col(E,i),col(E,j))) for i,j in ((0,1),(1,2))}
groups = {}
for G,g in word.items():
    if len(g) > 9:
        continue
    Gi = prod(g[::-1])
    for i,j in ((0,1),(1,2)):
        if neg(G,i) or neg(G,j):
            continue
        roots = (col(G,i),col(G,j))
        key = frozenset(roots)
        if key in standards or key in groups:
            continue
        R,T = (mul(mul(G,S[k]),Gi) for k in (i,j))
        groups[key] = (g,(i,j),roots,R,T)

def recognizer():
    @cache
    def steps(A):
        return tuple(mul(A,S[j]) if neg(A,j) else A for j in range(3))

    @cache
    def sep(p,q,z):
        # A word is sought whose stripped residuals end at e,e,non-e.
        # p=z or q=z can never separate, since all updates are deterministic.
        if z == E or p == z or q == z:
            return None
        if p == q == E:
            return ()
        best = None
        state = (p,q,z)
        for j,child in enumerate(zip(steps(p),steps(q),steps(z))):
            if child != state:
                tail = sep(*child)
                if tail is not None and (best is None or len(tail)+1 < len(best)):
                    best = tail + (j,)
        return best

    def residual(A,suffix):
        for j in reversed(suffix):
            A = steps(A)[j]
        return A

    return steps,sep,residual

joint, control, bylength = Counter(), Counter(), Counter()
smallest = {}
maxstates = totalstates = 0
for g,ij,roots,R,T in groups.values():
    steps,sep,residual = recognizer()
    RT,TR = mul(R,T),mul(T,R)
    RTR = mul(RT,R)
    assert RTR == mul(TR,T)
    for X,h in starts:
        x = word[X]
        original = len(g) <= 4 and len(x) <= 7
        if any(sum(a*b for a,b in zip(h,v)) <= 0 for v in roots):
            continue
        U,V = mul(R,X),mul(T,X)
        loss = int(not maximal(U)) + int(not maximal(V))
        if loss != 2 and not original:
            continue
        P,Q,Z = mul(RT,X),mul(TR,X),mul(RTR,X)
        t = sep(P,Q,Z)
        tj = None
        suffix = (0,1,0)
        if t is not None:
            prefix = sep(*(residual(A,suffix) for A in (P,Q,Z)))
            if prefix is not None:
                tj = prefix + suffix
        yes,jyes = t is not None,tj is not None
        if original:
            control[loss,yes,jyes] += 1
        if loss != 2:
            continue
        joint[text(ij),yes,jyes] += 1
        bylength[len(g),len(x)] += 1
        for mode,answer in (('unrestricted',t),('maximal',tj)):
            if answer is None:
                continue
            W = dem(answer)
            w = reduced(W)
            assert all(residual(A,w) == E for A in (P,Q))
            assert residual(Z,w) != E and (mode != 'maximal' or maximal(W))
            score = (len(w),len(g)+len(x),g,x,ij)
            if mode not in smallest or score < smallest[mode][0]:
                smallest[mode] = (score,dict(g=text(g),source=text(ij),x=text(x),
                    r=text(reduced(R)),s=text(reduced(T)),w=text(w),
                    P=text(reduced(P)),Q=text(reduced(Q)),Z=text(reduced(Z))))
    n = sep.cache_info().currsize
    maxstates = max(n,maxstates)
    totalstates += n
    steps.cache_clear()
    sep.cache_clear()

print("Distinct nonstandard conjugates by source:",
      dict(Counter(text(ij) for g,ij,roots,R,T in groups.values())))
print("Maximal starts by length:", sorted(Counter(len(word[X]) for X,h in starts).items()))
print("Original box control (ineligible endpoints, unrestricted separator, maximal separator):",
      sorted(control.items()))
assert sum(n for (loss,y,j),n in control.items() if loss == 2) == 33
assert control[2,False,False] == 33
print("Extended jointly hidden (source, unrestricted separator, maximal separator):",
      sorted(joint.items()))
print("Jointly hidden by conjugator length:",
      [(k,sum(n for (a,b),n in bylength.items() if a == k)) for k in range(1,10)])
print("Memoized residual triples summed across conjugates, largest single cache:",
      totalstates,maxstates)
print("Smallest separating tops, if any:", {m:v[1] for m,v in smallest.items()})
```
