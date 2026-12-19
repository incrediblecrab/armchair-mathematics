```python
from itertools import combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from math import gcd
from time import monotonic

# Audit the codimension-18 restriction, without assuming the flag dimension
# formula. A strict 3-dimensional fiber requires at least k+6 dimensions
# in the total hive cone with k allowed gaps (including 3 affine heights).
P=[(i,j) for i in range(9) for j in range(9-i)]
I=[p for p in P if min(*p,8-sum(p))>0]
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; rh=[]
for p in P:
    ring=[(p[0]+u,p[1]+v) for u,v in V]
    for j,q in enumerate(ring[:3]):
        x,y=ring[j-1],ring[j+1]
        if all(t in P for t in (q,x,y)):
            E[p,q]=E[q,p]=1<<len(rh)
            rh.append((p,q,x,y))
def bits(s):
    while s:
        b=s&-s; s-=b
        yield b.bit_length()-1
paths=[[(t,0) for t in range(9)],[(8-t,t) for t in range(9)],[(0,8-t) for t in range(9)]]
bd={p:1<<(7*i+j) for i,path in enumerate(paths) for j,p in enumerate(path[1:-1])}
def ring(p):
    return [E.get((p,(p[0]+x,p[1]+y)),0) for x,y in V]
adj=defaultdict(list)
net=defaultdict(int)
for p in I:
    es=ring(p)
    for k in range(6):
        a,b,c=es[k],es[(k+1)%6],es[(k+3)%6]|es[(k+4)%6]
        adj[a].append((b,c)); adj[b].append((a,c))
    ends=[]; rays=[]
    for dx,dy in V:
        q=p; edges=0
        while q in I:
            r=q[0]+dx,q[1]+dy
            edges|=E[q,r]; q=r
        ends.append(bd[q]); rays.append(edges)
    for inds in [(0,3),(1,4),(2,5),(0,2,4),(1,3,5)]:
        key=reduce(int.__or__,(ends[j] for j in inds))
        net[key]|=reduce(int.__or__,(rays[j] for j in inds))
def close(s):
    todo=s
    while todo:
        b=todo&-todo; todo-=b
        for a,c in adj[b]:
            if s&a:
                t=c&~s; todo|=t; s|=t
    return s
base=[[close(sum(sum(ring(p)) for j,p in enumerate(path[1:-1]) if not m>>j&1))
       for m in range(128)] for path in paths]
RF=[sum(1<<P.index(p) for p in r) for r in rh]
RI=[sum(1<<I.index(p) for p in r if p in I) for r in rh]
RQ=[{I.index(p):v for p,v in zip(r,(1,1,-1,-1)) if p in I} for r in rh]
def rank2(s,rows,stop):
    piv={}
    for i in bits(s):
        x=rows[i]
        while x:
            k=x.bit_length()
            if k not in piv:
                piv[k]=x
                if len(piv)>=stop: return stop
                break
            x^=piv[k]
    return len(piv)
@lru_cache(12000)
def at_least_four(s):
    if rank2(s,RI,18)>=18: return False
    piv={}
    for i in bits(s):
        v=RQ[i].copy()
        while v:
            k=min(v)
            if k not in piv:
                g=reduce(gcd,v.values())
                piv[k]={i:a//g for i,a in v.items()}
                if len(piv)>=18: return False
                break
            w=piv[k]; a,b=v[k],w[k]; g=gcd(a,b); a//=g; b//=g
            v={i:x for i in v.keys()|w.keys() if (x:=b*v.get(i,0)-a*w.get(i,0))}
    return True
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
cod=[]
for m in range(128):
    cuts=[0]+[j for j in range(1,8) if m>>(j-1)&1]+[8]
    cod.append(sum((b-a)*(b-a-1)//2 for a,b in zip(cuts,cuts[1:])))
def code(a,b,c): return a|(b<<7)|(c<<14)
def orbit(p):
    return {code(*q) for r in (p,tuple(rev[x] for x in p)) for q in permutations(r)}
order=defaultdict(list)
for p in combinations_with_replacement(range(128),3):
    if p<=tuple(sorted(rev[m] for m in p)):
        order[sum(m.bit_count() for m in p)].append(p)
ALL=(1<<len(rh))-1
netlist=list(net.items())
netok=[[sum(1<<j for j,(k,s) in enumerate(netlist) if (k>>(7*i)&127)&~m==0)
        for m in range(128)] for i in range(3)]
high=bytearray(1<<21); stats=Counter(); remaining=defaultdict(list)
start=monotonic()
for k,patterns in sorted(order.items()):
    for p in patterns:
        a,b,c=p; w=code(*p); cs=sum(cod[m] for m in p)
        if any(high[w^(1<<j)] for j in bits(w)):
            reason="contains certified dimension-four support"
        else:
            s=close(base[0][a]|base[1][b]|base[2][c])
            if rank2(s,RI,19)>=19:
                stats[cs==18,"fiber dimension at most two"]+=1; continue
            if rank2(s,RF,40-k)>=40-k:
                stats[cs==18,"total dimension below k+6"]+=1; continue
            supports=netok[0][a]&netok[1][b]&netok[2][c]
            z=ALL
            for j in bits(supports): z&=~netlist[j][1]
            assert z&s==s
            if at_least_four(z): reason="line/tripod support dimension at least four"
            else:
                remaining[cs].append(p); continue
        stats[cs==18,reason]+=1
        for v in orbit(p): high[v]=1
print("all symmetry classes",sum(map(len,order.values())),"elementary support masks",len(netlist))
print("exclusions by (nominal codimension 18, reason)",sorted(stats.items()))
print("not decided by elementary ranks/supports, by nominal codimension:",
      sorted((k,len(v)) for k,v in remaining.items()))
print("first examples outside codimension 18:",[(k,v[:2]) for k,v in sorted(remaining.items()) if k!=18])
print("seconds",round(monotonic()-start,1))
```
