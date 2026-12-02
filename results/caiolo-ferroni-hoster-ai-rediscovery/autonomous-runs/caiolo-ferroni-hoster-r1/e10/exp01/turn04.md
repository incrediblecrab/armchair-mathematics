```python
from fractions import Fraction
from math import comb, factorial
from operator import mul
from time import monotonic

# Test whether the Boolean polynomial itself interlaces every non-Boolean
# coefficient, including at the Boolean root nearest zero.
def boolean(n):
    g = [1]
    for r in range(1, n):
        h = [0]*(r//2+1)
        for i,c in enumerate(g):
            h[i] += (i+1)*c
            if i+1 < len(h):
                h[i+1] += 2*(r-1-2*i)*c
        g = h
    return tuple(g)

def sign(g,z):
    a, shift = -z.numerator, z.denominator.bit_length()-1
    assert z.denominator == 1 << shift
    v = g[-1]
    for k,c in enumerate(reversed(g[:-1]),1):
        v = a*v + (c << (k*shift))
    return (v>0)-(v<0)

def boolean_boxes(n,g):
    d = len(g)-1
    for res in (16,64,256):
        boxes = []
        prev, s = Fraction(0), 1
        for e in range(-n-2,2*n.bit_length()+4):
            step = Fraction(2)**e / res
            for i in range(res,2*res):
                z = i*step
                w = sign(g,z)
                if not w:
                    continue
                if s!=w:
                    a,b = prev,z
                    for _ in range(n+24):
                        c = (a+b)/2
                        v = sign(g,c)
                        if v==0:
                            a = b = c
                            break
                        if v==s:
                            a = c
                        else:
                            b = c
                    boxes.append((a,b))
                prev,s = z,w
        if len(boxes)==d:
            return boxes
    raise ArithmeticError(("Boolean root isolation",n))

def profiles(n):
    d = (n-1)//2
    # Reverse-natural event labels turn the flag h entries into counts
    # of linear extensions with a prescribed descent set. Thus the sum
    # of the C_lambda coefficients is <= n!, and H digits fit this base.
    bits = (factorial(n)<<n).bit_length()+2
    B = 1<<bits
    masks = [(1<<(bits*(d+1-j)))-1 for j in range(d+1)]
    f = [[]]
    for a in range(1,n+1):
        row = []
        v = 0
        for j,m in enumerate(masks):
            v = (v + (1-B)*pow(1+j*(1-B),a-1,m+1)) & m
            row.append(v)
        f.append(row)
    tri = [[comb(n-1-2*i,j-i) for i in range(j)] for j in range(d+1)]
    def extend(row,a):
        return [(u*v)&m for u,v,m in zip(row,f[a],masks)]
    def walk(left,low,p,row):
        vals = extend(row,left)
        v = ((1-B)*sum(c<<(bits*j) for j,c in enumerate(vals))) & masks[0]
        g = []
        for t in tri:
            g.append((v&(B-1))-sum(map(mul,t,g)))
            v >>= bits
        assert min(g)>0 and g[0]==1
        yield p+(left,),tuple(g)
        for a in range(low,left//2+1):
            yield from walk(left-a,a,p+(a,),extend(row,a))
    yield from walk(n,1,(),[1]*(d+1))

start = monotonic()
for n in range(9,53):
    tick = monotonic()
    bg = boolean(n)
    boxes = boolean_boxes(n,bg)
    # A single integer dot product gives a rigorous lower bound for the
    # signed value on the ENTIRE root bracket, not just its midpoint.
    scale = 1 << ((factorial(n)<<n).bit_length()+48)
    W = []
    for j,(a,b) in enumerate(boxes):
        row = []
        for k in range(len(bg)):
            c = scale*(a**k if (j+k)%2==0 else -(b**k))
            row.append(c.numerator//c.denominator)
        W.append(tuple(row))
    count, issue = 0,None
    for p,g in profiles(n):
        count += 1
        if p[-1]==1:
            assert g == bg
            continue
        for j,row in enumerate(W):
            if sum(map(mul,row,g))<=0:
                a,b = boxes[j]
                issue = (p,g,j+1,str(a),str(b),sign(g,a),sign(g,b))
                break
        if issue:
            break
    print(n,count,"strict Boolean interlacing" if not issue else ("inspect",issue),
          "seconds",round(monotonic()-start,1),flush=True)
    if issue or monotonic()-start + 1.4*(monotonic()-tick)>240:
        break
```
