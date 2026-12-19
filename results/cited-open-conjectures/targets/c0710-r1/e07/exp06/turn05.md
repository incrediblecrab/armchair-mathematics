```python
from math import gcd, isqrt, lcm
from collections import defaultdict
from functools import lru_cache
from sympy import primerange

# Turn 4 reduced the starting block to nP, n odd, with P=(24,168) on
# y²=x³+29x²-96x. Sieve the coefficient, not the slope or root height.
# X=(x+144)/168 must be square. At a pole or zero modulo p, allow it.
K, prime_limit, order_limit = 160, 180000, 16000
target = lcm(*range(1, K+1))

def add(U,V,p):
    if U is None: return V
    if V is None: return U
    x,y = U
    z,w = V
    if x == z:
        if (y+w)%p == 0: return None
        m = (3*x*x+58*x-96)*pow(2*y,-1,p)%p
    else:
        m = (w-y)*pow(z-x,-1,p)%p
    h = (m*m-29-x-z)%p
    return h,(m*(x-h)-y)%p

def mul(n,P,p):
    S = None
    while n:
        if n&1: S = add(S,P,p)
        n >>= 1
        if n: P = add(P,P,p)
    return S

# Determine exact orders <= order_limit by baby steps and giant steps.
def small_order(p):
    P = (24%p,168%p)
    b = isqrt(order_limit)+1
    baby = {None:0}
    U = None
    for i in range(1,b+1):
        U = add(U,P,p)
        if U is None: return i
        if i<b: baby[U] = i
    D = U
    for j in range(1,(order_limit+b-1)//b+1):
        if U in baby:
            o = j*b-baby[U]
            return o if o<=order_limit else 0
        U = add(U,D,p)
    return 0

by_order = defaultdict(list)
for p0 in primerange(11, prime_limit+1):
    p = int(p0)
    o = small_order(p)
    if o and target%o == 0:
        by_order[o].append(p)

@lru_cache(maxsize=60000)
def permitted(p,r):
    U = mul(r,(24%p,168%p),p)
    return U is None or pow((U[0]+144)*168%p,(p-1)//2,p) != p-1

print("good primes with usable order; distinct orders:",
      sum(map(len,by_order.values())), len(by_order), flush=True)
M, survivors = 2, {1}
used = []
for k in range(3,K+1):
    L = lcm(M,k)
    if L == M: continue
    choices = L//M
    if len(survivors)*choices > 150000:
        print("stopping before large lift at",k,flush=True)
        break
    lifted = {a+j*M for a in survivors for j in range(choices)}
    known = {n%L for n in (1,-1,5,-5)}
    rules = [(o,p) for o,ps in by_order.items() if L%o==0 and M%o!=0
             for p in ps]
    # Favor mixed orders so signs at different prime divisors are linked.
    rules.sort(key=lambda op:(-gcd(M,op[0]), op[1]))
    for o,p in rules:
        if lifted == known: break
        new = {n for n in lifted if permitted(p,min(n%o,(-n)%o))}
        assert known <= new
        if len(new) < len(lifted):
            used.append((k,o,p,len(lifted),len(new)))
        lifted = new
    M,survivors = L,lifted
    if len(survivors)!=len(known) or k in (16,32,64,128):
        print("level, modulus digits, survivors, known:", k,len(str(M)),
              len(survivors),len(known),flush=True)

assert all((-n)%M in survivors for n in survivors)
print("final modulus:",M)
print("survivor count:",len(survivors))
print("first absolute residue representatives:",
      sorted({min(n,M-n) for n in survivors})[:24])
print("number of strict prime filters:",len(used))
print("first and last strict filters (level,order,p,before,after):",
      used[:4],used[-4:])
first_unresolved = min(n if n>5 else n+M for n in survivors)
print("first unexcluded positive coefficient >5:",first_unresolved)
print("below it, positive survivors:",
      sorted(n for n in survivors if 0<n<first_unresolved))
```
