```python
from fractions import Fraction as F
from collections import Counter
from time import monotonic
from sympy import Poly, symbols

# The missing cross-comparison is the j=2 case below; j=1 is the
# hypothesis itself. Expanding the j=2 comparison by one more row
# introduces a three-index gap. Test whether this sign argument can
# use a whole ladder of comparisons, or whether the ladder breaks.
# For b=i+j, compare A[r,i] to A[r,b] after j-1 singleton insertions.
# The resulting degrees differ by exactly one.

x = symbols("x")

def U(m,p):
    q = [0]*(len(p)+1)
    for h,v in enumerate(p):
        q[h] += (h+1)*v
        q[h+1] += (m-h)*v
    return q

def add(p,q):
    a = p[:] + [0]*max(0,len(q)-len(p))
    for j,c in enumerate(q):
        a[j] += c
    return a

def sign(p,t):
    n, h = t.numerator, t.denominator.bit_length()-1
    v, shift = p[-1], 0
    for c in reversed(p[:-1]):
        shift += h
        v = n*v + (c << shift)
    return (v>0)-(v<0)

def shrink(p,I):
    a,b,s = I
    c = (a+b)/2
    v = sign(p,c)
    if not v:
        return (a+c)/2,(b+c)/2,s
    return (c,b,s) if v==s else (a,c,s)

def isolate(p):
    d = len(p)-1
    if not d:
        return []
    exps = [u.bit_length()-v.bit_length() for u,v in zip(p,p[1:])]
    lo,hi = min(exps)-2,max(exps)+2
    for mesh in (4,8,16,32,64):
        grid = [-F(2)**hi]
        for e in range(hi-1,lo-1,-1):
            step = F(2)**e/mesh
            grid.extend(-j*step for j in range(2*mesh-1,mesh-1,-1))
        grid.append(F(0))
        nodes = [(t,s) for t in grid if (s:=sign(p,t))]
        I = [(a,b,s) for (a,s),(b,v) in zip(nodes,nodes[1:]) if s!=v]
        if len(I)==d:
            return I
    P = Poly.from_list(p[::-1],x,domain="ZZ")
    print("isolation fallback: degree, square-free degree, negative roots:",
          d,P.sqf_part().degree(),P.sqf_part().count_roots(-float("inf"),0),
          flush=True)
    raise ArithmeticError("sign brackets did not exhaust the degree")

def compare(p,I,q):
    assert len(p)==len(q)+1
    # In ascending order, q must have sign (-1)^(deg(q)-h) at
    # root h of p (zero-based). Matching at both bracket endpoints
    # forces all deg(q) roots into the intervening gaps by sign change.
    for h in range(len(I)):
        expected = (-1)**(len(q)-1-h)
        for _ in range(6):
            a,b,s = I[h]
            if sign(q,a)==sign(q,b)==expected:
                break
            I[h] = shrink(p,I[h])
        else:
            break
    else:
        return None

    J = isolate(q)
    for _ in range(120):
        B = sorted([(a,b,0,j) for j,(a,b,_) in enumerate(I)] +
                   [(a,b,1,j) for j,(a,b,_) in enumerate(J)])
        bad = set()
        for v,w in zip(B,B[1:]):
            if v[1]>w[0]:
                bad.update((v[2:],w[2:]))
        if not bad:
            for n,v in enumerate(B):
                if v[2]!=n%2:
                    return ("first wrong rank",n,
                            [(z[2],str(z[0]),str(z[1]))
                             for z in B[max(0,n-1):n+2]])
            return None
        for tag,j in bad:
            K,f = (I,p) if tag==0 else (J,q)
            K[j] = shrink(f,K[j])
    P,Q = (Poly.from_list(a[::-1],x,domain="ZZ") for a in (p,q))
    G = P.gcd(Q)
    if G.degree():
        return ("shared factor",str(G.as_expr()))
    raise ArithmeticError("coprime brackets need further refinement")

row = [[1,1],[1]]
tests, failures = Counter(), Counter()
first = {}
start = monotonic()
for r in range(2,37):
    old,row = row,[]
    for i in range(r+1):
        m = 3*(r-1)-i
        row.append(U(m+1,add(old[i-1] if i else [],
                             U(m,old[i]) if i<r else [])))
    I = [isolate(p) for p in row]
    for b in range(1,r+1):
        q = row[b]
        for j in range(1,b+1):
            i = b-j
            result = compare(row[i],I[i],q)
            tests[j] += 1
            if result is not None:
                failures[j] += 1
                if j not in first:
                    first[j] = (r,i,b)
                    if len(first)<=4:
                        print("ladder failure (r,i,b), gap, exact witness:",
                              (r,i,b),j,result,flush=True)
                        print("original A[r,i], A[r,b] distinct negative root counts:",
                              len(I[i]),len(I[b]),flush=True)
            if j<b:
                q = U(3*r-b+j-1,q)
    if r in (12,24,36):
        print("through r",r,"comparisons",sum(tests.values()),
              "adjacent failures",failures[1],"cross failures",failures[2],
              "wider failures",sum(v for j,v in failures.items() if j>2),
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>215:
        break
print("last complete row:",r)
print("gap: (tested,failed,first failed indices)",
      {j:(tests[j],failures[j],first.get(j)) for j in sorted(tests)})
```
