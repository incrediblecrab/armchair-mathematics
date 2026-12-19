```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import base64, hashlib, struct
import numpy as np
import networkx as nx

R = [
    (1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
]
reported = [
    [234,597,725,746,3968,4032],
    [85,106,420,1554,2696,3329],
]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,s):
    n = len(g)
    return tuple(a | (((s>>i)&1)<<n) for i,a in enumerate(g)) + (s,)

def paths(g,k=6,stop=False):
    c = [0]*k
    def dfs(i,blocked,j):
        c[j] += 1
        if j==k-1:
            return stop
        return any(dfs(u,blocked|g[i]|(1<<i),j+1) for u in bits(g[i]&~blocked))
    for i in range(len(g)):
        if dfs(i,1<<i,0):
            return True
    return False if stop else [c[0]]+[x//2 for x in c[1:]]

def trap(g,h,k):
    n = len(g)
    zone = (1<<h)-1
    N = [a|(1<<i) for i,a in enumerate(g)]
    T = np.full((n,)*k,zone,dtype=np.uint32)
    for axis in range(k):
        shape=[1]*k
        shape[axis]=n
        T &= ~np.asarray(N,dtype=np.uint32).reshape(shape)
    tables = []
    for off in range(0,h,8):
        tab=[0]*256
        for b in range(1,256):
            lo=b&-b
            r=off+lo.bit_length()-1
            tab[b]=tab[b^lo] | (N[r]&zone if r<h else 0)
        tables.append(np.asarray(tab,dtype=np.uint32))
    hist=[]
    idx=tuple(np.array(q) for q in zip(*combinations_with_replacement(range(n),k)))
    while True:
        hist.append(sum(int(a).bit_count() for a in T[idx]))
        U=np.zeros_like(T)
        for j,tab in enumerate(tables):
            U |= tab[(T>>(8*j))&255]
        for ax in range(k):
            A=np.moveaxis(U,ax,0)
            B=np.empty_like(A)
            for i,ns in enumerate(N):
                B[i]=np.bitwise_and.reduce(A[list(bits(ns))],axis=0)
            U=np.moveaxis(B,0,ax)
        U &= T
        if np.array_equal(U,T):
            return T,hist
        T=U

def partial(r,traces,edges=()):
    # v has label 12; its neighbors follow it.
    g=add(r,0)
    for j,s in enumerate(traces):
        inc=sum(1<<(13+i) for i in range(j) if (i,j) in edges)
        g=add(g,s|(1<<12)|inc)
    return g

# Include zero traces: a neighbor of v need not touch R. Leave all
# 22-12-d-1 or 23-12-d-1 exterior vertices unassigned at this stage.
for rid,r in enumerate(R):
    types=[0]+sorted(reported[rid])
    opts={}
    cert=[]
    for a,b in combinations_with_replacement(types,2):
        good=[]
        for e in (0,1):
            g=partial(r,(a,b),[(0,1)] if e else [])
            if paths(g,stop=True):
                continue
            T,hist=trap(g,12,2)
            if np.all(T):
                good.append(e)
            else:
                i,j=map(int,np.argwhere(T==0)[0])
                cert.append((a,b,e,i,j,len(hist)-1))
        opts[a,b]=good
    print("R",rid,"P6-free pair-game pruning certificates",
          "(trace1,trace2,edge,winning cop pair,full fixed-point depth):",cert)
    for d in range(1,11):
        ledger=Counter()
        survivors=[]
        for tr in combinations_with_replacement(types,d):
            if not tr[-1]:
                continue
            ledger["nonempty"]+=1
            if max(r[i].bit_count()+sum(s>>i&1 for s in tr) for i in range(12))>d:
                continue
            if any(1+s.bit_count()>d for s in tr):
                continue
            ledger["basic_degree"]+=1
            prs=list(combinations(range(d),2))
            if any(not opts[tr[i],tr[j]] for i,j in prs):
                continue
            ledger["pair_game"]+=1
            forced=[(i,j) for i,j in prs if opts[tr[i],tr[j]]==[1]]
            g=partial(r,tr,forced)
            if max(a.bit_count() for a in g)>d:
                continue
            ledger["forced_degree"]+=1
            survivors.append(tr)
        print("R,d,admissible host orders,branch counts:",rid,d,
              [n for n in (22,23) if 12+1+d<=n],dict(ledger),
              "surviving multisets:",survivors[:30],
              "unprinted:",max(0,len(survivors)-30),flush=True)

# Explicit completed test. X is an independent 5-set of identical
# neighbors of v with trace s. Five more neighbors Y have trace zero.
# X is complete to Y. All freedom inside Y is allowed.
def completion(r,s,Y):
    g=partial(r,[s]*5+[0]*5,
              [(i,j) for i in range(5) for j in range(5,10)]+
              [(5+i,5+j) for i,j in Y])
    assert len(g)==23 and g[12].bit_count()==max(a.bit_count() for a in g)==10
    assert (g[12]|(1<<12)) ^ ((1<<23)-1) == (1<<12)-1
    return g

r=R[1]
s=85
G=completion(r,s,[])
Q=partial(r,[s])
Tq,hq=trap(Q,12,2)
Tg,hg=trap(G,12,2)
# Both maps (cop movement and safe robber options) checked independently
# on every ordered placement. Dump only the quotient's upper triangle.
pi=list(range(13))+[13]*5+[12]*5
assert np.array_equal(Tg,Tq[np.ix_(pi,pi)])
assert np.all(Tq)
N=[a|(1<<i) for i,a in enumerate(G)]
for a,b in combinations_with_replacement(range(23),2):
    mask=int(Tq[pi[a],pi[b]])
    assert not mask&(N[a]|N[b])
    for u in bits(N[a]):
        for v in bits(N[b]):
            nxt=int(Tq[pi[u],pi[v]])
            assert all(N[z]&nxt for z in bits(mask))
packed=b"".join(struct.pack("<H",int(Tq[a,b]))
                for a,b in combinations_with_replacement(range(14),2))
Tu,hu=trap(G,23,3)
print("EXPLICIT HOST (empty Y), adjacency masks:",G)
print("P1..P6:",paths(G),"parked pair placement coverage:",
      np.count_nonzero(np.triu(Tg)), "/", 23*24//2,
      "unordered parked state counts:",hg,
      "unrestricted three-cop unordered state counts:",hu,
      "unrestricted final covered placements:",np.count_nonzero(Tu))
print("quotient parked certificate, (a,b) lex a<=b<14, uint16 LE, base64:",
      base64.b64encode(packed).decode(),flush=True)

# Exhaust all completions of this duplicate-trace shape, grouping only by
# isomorphisms of the otherwise unmarked five zero-trace vertices.
atlas5=[g for g in nx.graph_atlas_g() if len(g)==5]
agg=Counter()
for s in sorted(reported[1]):
    for y in atlas5:
        g=completion(r,s,[tuple(sorted(e)) for e in y.edges()])
        p=paths(g)
        assert not p[-1]
        A,ha=trap(g,12,2)
        B,hb=trap(g,23,3)
        key=(bool(np.all(A)),bool(np.all(B)))
        agg[key]+=1
        if key[1]:
            rel=b"".join(struct.pack("<I",int(B[C])) for C in
                         combinations_with_replacement(range(23),3))
            print("UNRESTRICTED WITNESS",g,p,base64.b64encode(rel).decode(),flush=True)
print("six labeled residual traces x 34 unlabeled Y graphs, "
      "(parked evasion, unrestricted three-cop evasion):",dict(agg))
```
