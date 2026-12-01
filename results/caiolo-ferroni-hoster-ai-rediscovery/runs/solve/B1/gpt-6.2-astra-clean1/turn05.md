```python
from math import comb, prod
from functools import cache
from itertools import combinations
q=17; n=q**4
@cache
def G(d,i):
    return prod(q**(d-j)-1 for j in range(i))//prod(q**(j+1)-1 for j in range(i))
@cache
def alpha(d,m,S):
    if not S:return 1
    s=S[-1]
    return sum(G(d,i)*comb(m,s-i)*alpha(i,s-i,S[:-1]) for i in range(max(0,s-m),min(d,s)+1))
def new_alpha(S):
    x=alpha(8,n,S)
    if S and S[-1]==4:
        x+=q**16*(alpha(4,1,S[:-1])-alpha(4,1,S))
    return x
def beta(S,af):
    return sum((-1)**(len(S)-k)*sum(af(T) for T in combinations(S,k)) for k in range(len(S)+1))
sets=[(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]
vals=[]
for S in sets:
    v=[beta(S,f) for f in [lambda T:alpha(8,n,T),lambda T:alpha(4,1,T),new_alpha]]
    assert v[0]-q**16*v[1]==v[2]
    print(S,*v)
    vals.append(v[2])
a,b,c=vals[0],sum(vals[1:4]),vals[4]
print('n,blocks,elements',n,q**16,G(8,1)+n)
print('gamma',a,b,c)
print('H',a,4*a+b,6*a+2*b+c,4*a+b,a)
print('disc',b*b-4*a*c)
```

