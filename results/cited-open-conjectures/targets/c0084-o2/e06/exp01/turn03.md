```python
from math import gcd
from collections import Counter, defaultdict

def mv(M,p):
    a,b,c,d=M
    x,y=p
    return a*x+b*y,c*x+d*y
def mm(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
Id=(1,0,0,1)
S1=(-1,0,3,1)
S2=(1,1,0,-1)
St=(1,0,-3,-1)
F=[Id]
for m in F:
    for s in (S1,S2):
        n=mm(m,s)
        if n not in F: F.append(n)
mul=[[F.index(mm(m,n)) for n in F] for m in F]
S=((0,1,F.index(St)),(0,0,F.index(S1)),(0,0,F.index(S2)))
E=(0,0,0)
def times(u,v):
    a,b,f=u
    x,y=mv(F[f],v[:2])
    return a+x,b+y,mul[f][v[2]]

def hull(S):
    S=sorted(S)
    def half(S):
        H=[]
        for x,y in S:
            while len(H)>=2:
                a,b=H[-2]; c,d=H[-1]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                H.pop()
            H.append((x,y))
        return H
    return (half(S)[:-1]+half(S[::-1])[:-1]) if len(S)>1 else S

def analyze(N):
    words={E:""}; layer={E:{E}}
    defects=Counter(); eg={}; normals=Counter()
    for L in range(1,N+1):
        nxt={}
        for w,I in layer.items():
            for i,s in enumerate(S):
                z=times(w,s)
                if z in words: continue
                words[z]=words[w]+str(i)
                J=I|{times(u,s) for u in I}
                nxt[z]=J
                bins=defaultdict(set)
                for a,b,f in J: bins[f].add((a,b))
                for f,P in bins.items():
                    H=hull(P)
                    sides=list(zip(H,H[1:]+H[:1]))
                    edge=area=0
                    for (a,b),(c,d) in sides:
                        n=gcd(c-a,d-b)
                        if n: normals[((d-b)//n,(a-c)//n)]+=1
                        edge+=n
                        area+=a*d-b*c
                    size=(area+edge)//2+1
                    miss=size-len(P)
                    defects[miss]+=1
                    if miss and miss not in eg:
                        eg[miss]=(words[z],f,H,sorted(P)[:12])
        layer=nxt
    print("lattice holes by finite-state slice:",defects)
    print("first exceptions:",sorted(eg.items())[:5])
    print("primitive hull normals:",sorted(normals.items()))
analyze(36)
```
