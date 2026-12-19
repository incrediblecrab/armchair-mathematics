```python
from math import comb
from sympy import primerange
from collections import Counter

n = 8276
layers = [s+i for s in (0,4129,8258) for i in range(19)]
masks = (0x3ffff80000, 0x0, 0x155557ffffaaaaa, 0x15555400002aaaa)
primes = list(primerange(3900,4134)) + list(primerange(7800,8274))

def support(p):
    a,r = divmod(n-3,p)
    return [j*p+i for j in range(a+1) for i in range(r+4)]

supp = {p:support(p) for p in primes}

def extensions(p,known):
    a,r = divmod(n-3,p)
    c = [(-1)**i*comb(r,i)%p for i in range(r+1)]
    target = [0]*4
    cols = []
    for j in range(a+1):
        f = (-1)**j*comb(a,j)
        for i in range(r+4):
            k = j*p+i
            v = tuple(f*c[i-t]%p if 0<=i-t<=r else 0 for t in range(4))
            if k not in known:
                cols.append((k,v))
            elif known[k]:
                for t in range(4):
                    target[t] -= v[t]
    h = len(cols)//2
    def sums(vs):
        out = [(0,0,0,0)]
        for _,(a,b,c,d) in vs:
            out += [((x+a)%p,(y+b)%p,(z+c)%p,(w+d)%p) for x,y,z,w in out]
        return out
    left = {}
    for lm,v in enumerate(sums(cols[:h])):
        left.setdefault(v,[]).append(lm)
    A,B,C,D = target
    for rm,(x,y,z,w) in enumerate(sums(cols[h:])):
        for lm in left.get(((A-x)%p,(B-y)%p,(C-z)%p,(D-w)%p),()):
            m = lm | (rm<<h)
            yield {k:(m>>i)&1 for i,(k,_) in enumerate(cols)}

def intervals(S):
    out=[]
    for k in sorted(S):
        if out and k==out[-1][1]+1:
            out[-1]=(out[-1][0],k)
        else:
            out.append((k,k))
    return out

states = [(i,{k:(m>>j)&1 for j,k in enumerate(layers)}) for i,m in enumerate(masks)]
known_positions = set(layers)
remaining = set(primes) - {8273,8269,4133,4129}
while remaining and states:
    choices = sorted((len(set(supp[p])-known_positions),-p) for p in remaining)
    count,np = choices[0]
    p = -np
    if count>30 or len(states)>128:
        print("next choices:", [(u,-v) for u,v in choices[:12]])
        break
    states = [(tag,d|ext) for tag,d in states for ext in extensions(p,d)]
    known_positions.update(supp[p])
    remaining.remove(p)
    print("p, new layers, survivors by initial mask:",p,count,dict(Counter(i for i,_ in states)),flush=True)
print("assigned blocks:",intervals(known_positions))
for tag,d in states[:10]:
    print("mask index and occupied intervals:",tag,intervals(k for k in d if d[k])[:40])
```
