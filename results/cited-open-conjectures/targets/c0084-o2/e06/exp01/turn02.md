```python
from pathlib import Path
import sys
work=next(Path(".").glob("lookup-g2-*/g2.py")).parent
sys.path.insert(0,str(work.resolve()))
from g2 import *
from math import gcd
from collections import defaultdict, Counter

def hull(P):
    S=sorted(P)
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
    G=[E]; words={E:""}; ideals={E:{E}}
    defects=Counter(); eg={}; normals=Counter()
    for w in G:
        word=words[w]
        if len(word)>=N: continue
        for i,s in enumerate(S):
            z=times(w,s)
            if z in words: continue
            G.append(z); words[z]=word+str(i)
            I=ideals[w]|{times(u,s) for u in ideals[w]}
            ideals[z]=I
            bins=defaultdict(set)
            for a,b,f in I: bins[f].add((a,b))
            for f,P in bins.items():
                H=hull(P)
                for (a,b),(c,d) in zip(H,H[1:]+H[:1]):
                    n=gcd(c-a,d-b)
                    if n: normals[( (d-b)//n,(a-c)//n)]+=1
                if len(H)<=1: size=len(H)
                elif len(H)==2: size=1+gcd(H[1][0]-H[0][0],H[1][1]-H[0][1])
                else:
                    area=sum(a*d-b*c for (a,b),(c,d) in zip(H,H[1:]+H[:1]))
                    edge=sum(gcd(c-a,d-b) for (a,b),(c,d) in zip(H,H[1:]+H[:1]))
                    size=(area+edge)//2+1
                miss=size-len(P)
                defects[miss]+=1
                if miss and miss not in eg:
                    eg[miss]=(words[z],f,H,sorted(P)[:12])
        if len(word)>=2 and w not in [E]: ideals.pop(w,None)
    print("lattice holes by finite-state slice:",defects)
    print("first exceptions:",sorted(eg.items())[:5])
    print("primitive hull normals:",sorted(normals.items()))
analyze(26)
```

