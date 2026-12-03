```python
from math import comb
from functools import cache
from itertools import product
from collections import Counter

@cache
def ci(v,q=0):
    return tuple(map(lambda j: sum(sum(e)==j for e in box),
                     range(2*v-q+1))) if False else cipoly(v,q)

@cache
def cipoly(v,q):
    h=[1]
    for k in [2]*q+[3]*(v-q):
        h=[sum(h[i-t] for t in range(k) if 0<=i-t<len(h))
           for i in range(len(h)+k-1)]
    return tuple(h)

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    y=x
    z=0
    for j in range(i,0,-1):
        if not y: break
        k=j
        while comb(k+1,j)<=y: k+=1
        y-=comb(k,j)
        z+=comb(k+1,j+1)
    return z-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    # The reflected CI link is an O-sequence with strict growth from 2.
    if not (0<=x<=P[i] and 0<=y<=P[i+1]): return False
    k=len(P)-2-i
    return y<=grow(x,i) and P[i]-x<=grow(P[i+1]-y,k)

def purecaps():
    U=ci(5)
    def rec(h):
        i=len(h)
        if i==11:
            if sum(h)==125: yield tuple(h)
            return
        lo,hi=(7,U[i]) if i==7 else (0,0) if i>=8 else (0,U[i])
        if i<7: lo=max(lo,125-sum(h)-sum(U[i+1:8]))
        for y in range(lo,min(hi,125-sum(h))+1):
            if step(U,i-1,h[-1],y):
                yield from rec(h+[y])
    return list(rec([1,5,15]))

U,V=ci(5),ci(4)
caps=purecaps()
print("Pure a2=b2=15 paired-growth input:",len(caps))
print("Tail distribution:",sorted(Counter(a[7] for a in caps).items()))
print("Ranges of cap entries a3..a7:",[(min(a[i] for a in caps),max(a[i] for a in caps)) for i in range(3,8)])

@cache
def rowsplit(b):
    # For D=R/(I:l), C=R/(I,l), enforce b_i=D_{i-1}+C_i.
    # This is an existence test on integers, not a realizability test.
    possible=[]
    for s in range(4,16):
        # If s quadrics have height q, Noether normalization gives
        # at least binom(5-q+1,2) surviving degree-two monomials.
        q=next(j for j in range(1,6) if 15-comb(6-j,2)>=s)
        P=ci(5,q)
        d2=15-s
        c3=b[3]-d2
        if not (step(P,1,5,d2) and step(V,2,10,c3)): continue
        def at(H,i): return H[i] if 0<=i<len(H) else 0
        def trans(H,i,x,y):
            if i>=len(H)-1: return 0<=x<=at(H,i) and y==0
            return step(H,i,x,y)
        states={(d2,c3)}
        for i in range(3,11):
            nxt=set()
            for old,c in states:
                for d in range(min(at(P,i),b[i],b[i+1] if i<10 else 0)+1):
                    cn=at(b,i+1)-d
                    if trans(P,i-1,old,d) and trans(V,i,c,cn):
                        nxt.add((d,cn))
            states=nxt
            if not states: break
        if states: possible.append(s)
    return tuple(possible)

example=(1,5,15,25,30,26,16,7,0,0,0)
def refl(a): return tuple(x-y for x,y in zip(U,reversed(a)))
print("Displayed point-cap quotient/colon s possibilities:",rowsplit(refl(example)))
print("The projection-only split of (T) gave a contradiction before using a cap.")
print("Computing point-ideal splits on the wider input, grouped by b3:")
tally=Counter()
for a in caps:
    b=refl(a)
    tally[b[3],bool(rowsplit(b))]+=1
print(sorted(tally.items()))
```
