```python
# The 175 joint-spending rejections might still admit raw mask covers.
# Test that distinction directly, without imposing spending or connectivity in SAT.
import itertools as it
import os, json, tempfile
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

def tree_parts():
    trees = defaultdict(list)
    for n in range(1,11):  # A larger component already has negative capacity.
        seen = set()
        for G in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
            dist = nx.single_source_shortest_path_length(G,0)
            for flip in range(2):
                color = {i:(d+flip)%2 for i,d in dist.items()}
                def code(i,p):
                    return str(color[i])+"("+''.join(sorted(
                        code(j,i) for j in G[i] if j!=p))+")"
                key = min(code(i,None) for i in nx.center(G))
                if key in seen: continue
                seen.add(key)
                R = sorted(i for i in G if not color[i])
                C = sorted(set(G)-set(R))
                E = tuple((x,C.index(j)) for x,i in enumerate(R) for j in G[i])
                trees[n].append((len(R),len(C),E))
    return trees

def survivors(trees):
    for a in range(1,5):
        for b in range(a,(14-a)//2+1):
            c = 14-a-b
            for i,A in enumerate(trees[a]):
                for j,B in enumerate(trees[b]):
                    if a==b and i>j: continue
                    for k,C in enumerate(trees[c]):
                        if b==c and j>k: continue
                        if A[0]+B[0]+C[0]!=6: continue
                        x=y=0
                        E,parts=[],[]
                        for nr,nc,edges in (A,B,C):
                            parts.append([*range(x,x+nr),*range(6+y,6+y+nc)])
                            E.extend((x+u,y+v) for u,v in edges)
                            x+=nr; y+=nc
                        deg=[0]*14
                        for u,v in E:
                            deg[u]+=1; deg[6+v]+=1
                        if any(not 1<=5-d<=8 for d in deg[6:]): continue
                        leaf=[sum(deg[v]==1 for v in K) if min(deg)>0 else 0
                              for K in parts]
                        for pair in it.combinations_with_replacement(range(6),2):
                            X=tuple(pair.count(u) for u in range(6))
                            dr=tuple(5+z-d for z,d in zip(X,deg))
                            if min(dr)<1 or max(dr)>6: continue
                            if any(10-len(K)-sum(X[v] for v in K if v<6)<l
                                   for K,l in zip(parts,leaf)): continue
                            yield tuple(E),X,dr,tuple(5-d for d in deg[6:])

@lru_cache(None)
def possible(I,O,c):
    u,v=len(I),len(O)
    t=u+v
    if not u<=c<=t or max(I)>c: return False
    for a in range(max(0,c-t+3),min(3,c)+1):
        inside=(3,)*a+(4,)*(c-a)
        outside=(3,)*(3-a)+(4,)*(t-3-c+a)
        if any(d>v for d in outside): continue
        if sum(I)<sum(max(1,d-v) for d in inside): continue
        if any(sum(I[:j])>sum(min(d,j) for d in inside) for j in range(1,u+1)): continue
        if any(sum(O[:j])>sum(min(d,j) for d in outside)+sum(min(d-1,j) for d in inside)
               for j in range(1,v+1)): continue
        return True
    return False

@lru_cache(maxsize=256)
def options(E,D):
    t=len(D)
    nbr=[[] for _ in D]
    for e,(i,j) in enumerate(E): nbr[i].append((j,e))
    res=[]
    for U in range(1,1<<t):
        sel=[i for i in range(t) if U>>i&1]
        q=len(sel)
        hits=Counter(j for i in sel for j,e in nbr[i])
        if len(hits)>3: continue
        c=q+3-len(hits)
        I=tuple(sorted((D[i] for i in sel),reverse=True))
        O=tuple(sorted((d for i,d in enumerate(D) if not U>>i&1),reverse=True))
        if not possible(I,O,c): continue
        bits=sum(1<<e for i in sel for j,e in nbr[i] if hits[j]==1 and
                 all(D[z]+len(nbr[z])<=q+2 for z in sel if z!=i))
        if bits: res.append((U,c,bits))
    return res

def exact_pair(E,Ds,Os):
    pool=IDPool()
    cnf=[]
    witnesses=[[] for _ in E]
    blocks=[]
    def eq(lits,n,guard=None):
        clauses=CardEnc.equals(lits=lits,bound=n,vpool=pool).clauses if lits else (
            [] if n==0 else [[]])
        cnf.extend(C if guard is None else [-guard]+C for C in clauses)
    for side,(D,opts) in enumerate(zip(Ds,Os)):
        t=len(D)
        B=[[pool.id() for j in range(t)] for i in range(t)]
        blocks.append(B)
        triples=[pool.id() for _ in D]
        eq(triples,3)
        for i,d in enumerate(D):
            cnf.append([B[i][i]])  # Label low endpoints by a perfect matching.
            eq(B[i],d)
        for j in range(t):
            eq([B[i][j] for i in range(t)]+[triples[j]],4)
        for U,c,mask in opts:
            w=pool.id()
            for e in range(11):
                if mask>>e&1: witnesses[e].append(w)
            misses=[]
            for j in range(t):
                if U>>j&1: continue  # This column already meets U on its diagonal.
                b=pool.id()
                V=[B[i][j] for i in range(t) if U>>i&1]
                misses.append(b)
                cnf.extend([[-b,-v] for v in V])
                cnf.append([b]+V)
            eq(misses,t-c,w)
    cnf.extend(witnesses)
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        if not sol.solve(): return None
        M=set(sol.get_model())
    result=[[sum(1<<i for i,row in enumerate(B) if row[j] in M)
             for j in range(len(B))] for B in blocks]
    raw=[]
    for D,B,opts in zip(Ds,result,Os):
        assert sorted(z.bit_count() for z in B)==[3]*3+[4]*(len(D)-3)
        assert tuple(sum(z>>i&1 for z in B) for i in range(len(D)))==D
        assert all(z>>j&1 for j,z in enumerate(B))
        mask=0
        for U,c,bits in opts:
            if sum(bool(U&z) for z in B)==c: mask|=bits
        raw.append(mask)
    assert raw[0]|raw[1]==2047
    return result,raw

stats=Counter()
covers=[]
for E,X,dr,dc in survivors(tree_parts()):
    stats["after_degree_component_leaf"]+=1
    O=(options(E,dr),options(tuple((v,u) for u,v in E),dc))
    union=0
    for side in O:
        for U,c,m in side: union|=m
    if union!=2047: continue
    stats["raw_pair_SAT_calls"]+=1
    ans=exact_pair(E,(dr,dc),O)
    if ans is not None:
        stats["raw_pair_SAT"]+=1
        covers.append((E,X,dr,dc,ans))
    else:
        stats["raw_pair_UNSAT"]+=1
print(dict(stats),flush=True)
assert stats["after_degree_component_leaf"]==5471 and stats["raw_pair_SAT_calls"]==175
if covers:
    with tempfile.NamedTemporaryFile(mode="w",prefix="maskcovers-",suffix=".json",
                                     delete=False) as f:
        json.dump(covers,f)
        print("cover cases:",f.name,"first:",covers[0])
```
