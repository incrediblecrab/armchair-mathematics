```python
from fractions import Fraction as F
from math import comb
from sympy import Poly, symbols

# Before the final pair insertion, H_i = g + U_m(f) and
# H_{i+1} = f + U_{m-1}(a), where a=f_{i+1}, f=f_i, g=f_{i-1}.
# Three of the four lower-versus-upper comparisons follow from Lemmas 2–3.
# Test the missing sign condition U_{m-1}(a) strictly interlaces g.
# If it holds, the two positive sums interlace by the residue criterion.
x = symbols("x")

def U(m, p):
    b = [0]*(len(p)+1)
    for j,c in enumerate(p):
        b[j] += (j+1)*c
        b[j+1] += (m-j)*c
    return b

def add(p,q):
    b = p[:] + [0]*max(0,len(q)-len(p))
    for j,c in enumerate(q): b[j] += c
    return b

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
    if v == 0: return ((a+c)/2,(c+b)/2,s)
    return (c,b,s) if v == s else (a,c,s)

def isolate(p):
    d = len(p)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(p,p[1:])]
    lo, hi = min(exps)-2, max(exps)+2
    for mesh in (4,8,16,32,64):
        grid = [-F(2)**hi]
        for e in range(hi-1,lo-1,-1):
            step = F(2)**e/mesh
            grid.extend(-j*step for j in range(2*mesh-1,mesh-1,-1))
        grid.append(F(0))
        nodes = [(q,s) for q in grid if (s:=sign(p,q))]
        I = [(a,b,sa) for (a,sa),(b,sb) in zip(nodes,nodes[1:]) if sa != sb]
        if len(I) == d: return I
    raise ArithmeticError(("not isolated",d))

def compare(g,q):
    I,J = isolate(g),isolate(q)
    for _ in range(256):
        B = sorted([(a,b,0,j) for j,(a,b,_) in enumerate(I)] +
                   [(a,b,1,j) for j,(a,b,_) in enumerate(J)])
        overlaps = set()
        for v,w in zip(B,B[1:]):
            if v[1] > w[0]:
                overlaps.update((v[2:],w[2:]))
        if not overlaps:
            for n,(a,b,tag,j) in enumerate(B):
                if tag != n%2:
                    v = B[n-1] if n else B[n]
                    return ("order failure",n,tuple(map(str,v[:2])),v[2],
                            tuple(map(str,(a,b))),tag)
            return None
        for tag,j in overlaps:
            K,p = (I,g) if tag == 0 else (J,q)
            K[j] = shrink(p,K[j])
    G,Q = [Poly.from_list(p[::-1],x,domain="ZZ") for p in (g,q)]
    return ("unseparated",str(G.gcd(Q).as_expr()))

row = [[1,1],[1]]
tests = 0
fails = []
for r in range(2,65):
    old,row = row,[]
    for i in range(r+1):
        m = 3*(r-1)-i
        row.append(U(m+1,add(old[i-1] if i else [],
                             U(m,old[i]) if i<r else [])))
    indices = range(1,r) if r<=32 else range(r//2-2,r//2+3)
    for i in indices:
        g,q = row[i-1],U(3*r-i-1,row[i+1])
        assert len(g)==len(q)+1 and g[0]==comb(r,i-1) and q[0]==comb(r,i+1)
        result = compare(g,q)
        tests += 1
        if result is not None:
            fails.append((r,i))
            if len(fails)<=3:
                print("missing cross comparison fails; row r, center i, certificate:",
                      r,i,result,flush=True)
    if r in (16,32,48,64):
        print("through input row",r,"comparisons",tests,"failures",len(fails),flush=True)
print("first failed indices:",fails[:15])
```
