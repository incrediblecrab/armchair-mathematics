```python
from fractions import Fraction as F
from functools import cache
from math import factorial

# Enclose the truncation only at boundary nodes. Between adjacent nodes
# use linear interpolation with a second derivative bound, not an
# independent first-order enclosure for each summand on the whole cell.
S = 2**64
H = 64  # boundary mesh width 1/H

def enc(q):
    n, d = q.numerator*S, q.denominator
    return n//d, -((-n)//d)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def neg(a):
    return -a[1], -a[0]

def mul(a,b):
    v = [x*y for x in a for y in b]
    return min(v)//S, -((-max(v))//S)

def divn(a,n):
    assert n > 0
    return a[0]//n, -((-a[1])//n)

def log12(v):
    u = (v-1)/(v+1)
    assert 0 <= u <= F(1,3)
    p = sum((2*u**(2*j+1)/(2*j+1) for j in range(24)), F(0))
    return enc(p)[0], enc(p+2*u**49/(49*(1-u*u)))[1]

log2 = log12(F(2))

def logn(n):
    k = n.bit_length()-1
    r = log12(F(n,2**k))
    return k*log2[0]+r[0], k*log2[1]+r[1]

assert F(9**65,factorial(65)) < F(1,S)

def elementary(x,cosine):
    lo,hi = x
    assert 0 <= lo <= hi <= 9*S
    m = (lo+hi)//2
    arg = (m,m)
    term = total = (S,S)
    if cosine:
        factor = neg(mul(arg,arg))
        for j in range(2,65,2):
            term = divn(mul(term,factor),j*(j-1))
            total = add(total,term)
    else:
        factor = neg(arg)
        for j in range(1,65):
            term = divn(mul(term,factor),j)
            total = add(total,term)
    # Taylor remainder at m/S, plus the 1-Lipschitz displacement.
    err = 1+max(m-lo,hi-m)
    return total[0]-err,total[1]+err

data = [(n,(1,-2,1)[(n-1)%4],logn(n)) for n in range(1,65) if n%4]
def coord(i):
    assert S%H == 0
    return (i*(S//H),)*2

@cache
def amps(i):
    return tuple(elementary(mul(coord(i),L),False) for _,_,L in data)

@cache
def phases(j):
    return tuple(elementary(mul(coord(j),L),True) for _,_,L in data)

def node_lower(i,j):
    return sum(min(w*x*y for x in a for y in p)
               for (_,w,_),a,p in zip(data,amps(i),phases(j)))

il,ir,jb,jt = H//2,3*H//4,0,2*H
nodes = ({(i,j) for i in range(il,ir+1) for j in (jb,jt)} |
         {(i,j) for i in (il,ir) for j in range(jb,jt+1)})
v,ij = min((node_lower(i,j),(i,j)) for i,j in nodes)
node_bound = F(v,S*S)

# Either coordinate second derivative of Re(sum_{k<16} block_k)
# has absolute value at most sum |w_n| n^(-1/2) log(n)^2.
assert all(0 <= L[0] for _,_,L in data)
Mnum = sum(abs(w)*a[1]*L[1]**2 for (_,w,L),a in zip(data,amps(il)))
M = -((-Mnum)//(S**3))
edge_bound = node_bound-F(M,8*H**2)
full_bound = edge_bound-F(1,400)

def floor1000(q):
    return (1000*q.numerator)//q.denominator

print("boundary nodes:",len(nodes),"worst node (sigma,t):",F(ij[0],H),F(ij[1],H))
print("upper bound on both pure second derivatives:",M)
print("lower bounds in thousandths (nodes, whole boundary, after tail):",
      *(floor1000(q) for q in (node_bound,edge_bound,full_bound)))
# Re of the finite truncation is harmonic, so its boundary lower
# bound holds inside. Conjugation gives the same bound at -t.
assert full_bound > F(1,10)
```
