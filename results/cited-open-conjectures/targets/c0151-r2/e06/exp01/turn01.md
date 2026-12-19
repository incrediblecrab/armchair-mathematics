```python
from itertools import combinations, product
from fractions import Fraction as F
from math import lcm
import random
import numpy as np
import networkx as nx
from pysat.solvers import Solver

mask = int("2f5babdeeeedddbebffeffe7ff1a76057ffbb7fddbf776fc", 16)
base = (20,42,73,1,1,36,143,59,1,42,66,58,37,46,47,92,26,50,69,51)
G = nx.Graph()
G.add_nodes_from(range(20))
G.add_edges_from(e for k,e in enumerate(combinations(range(20),2)) if mask >> k & 1)
cliques = list(nx.enumerate_all_cliques(G))
omega = max(map(len,cliques))
K = [tuple(c) for c in cliques if len(c)==4]
assert omega == 4
def split(p,q):
    clauses = [list(i+1 for i in c) for c in cliques if len(c)==p+1]
    clauses += [list(-i-1 for i in c) for c in cliques if len(c)==q+1]
    with Solver(bootstrap_with=clauses) as s:
        return s.solve()
def color(k):
    clauses = [[k*i+c+1 for c in range(k)] for i in G]
    clauses += [[-(k*i+c+1),-(k*j+c+1)] for i,j in G.edges for c in range(k)]
    with Solver(bootstrap_with=clauses) as s:
        return s.solve()
chi = next(k for k in range(4,21) if color(k))
print("template: order,edges,omega,example clique,chi, splits(1+3,2+2):",
      len(G),G.number_of_edges(),omega,K[0],chi,split(1,3),split(2,2),flush=True)

A = nx.to_numpy_array(G,nodelist=range(20),dtype=int).astype(object)
B = 1-A
C = 4*B-1
def evaluate(w):
    w = np.array(w,dtype=object)
    n = sum(w)
    d = B@w
    mass = n*n-sum(w*d)
    if 16*mass <= 9*n*n:
        return None
    L = lcm(*d)
    h = w*(L//d)
    S = F(sum(h),L)
    den = 16*L
    Ynum = (C.T*h)@C
    Z = den*A+Ynum
    norm = F(w@(Z*Z)@w,den**2)
    slack = F(9*n*n,16)-norm
    E = Z-12*L
    err = F(w@(E*E)@w,den**2)
    budget = F(3*n*n,32)*(4-S)
    assert budget-err == slack and budget>0
    return F(mass,n*n), slack/(n*n), err/budget, S

rng = random.Random(1834509)
cases = {}
def add(group,w):
    cases.setdefault(tuple(w),group)
add("logged",base)
for a,b,c in product([1,4,16,40,82],repeat=3):
    w=list(base)
    w[3],w[4],w[8]=a,b,c
    add("three-exception grid",w)
for _ in range(900):
    w=[max(1,(v*rng.randint(2,30)+7)//16) for v in base]
    add("logged perturbations",w)
for quad in K:
    for mode in range(4):
        w=[rng.randint(1,4) for _ in G]
        for j in quad:
            w[j]=rng.randint(45,55) if mode<2 else rng.randint(8,150)
        if mode%2:
            for j in rng.sample(list(set(G)-set(quad)),3):
                w[j]=rng.randint(10,65)
        add("clique-concentrated",w)
for _ in range(1000):
    add("diffuse", [rng.choice([1,2,4,8,16,32,64]) for _ in G])

stats={}
worst={}
near={}
for w,grp in cases.items():
    out=evaluate(w)
    for level in ["density", "Ando-Lin"]:
        key=(grp,level)
        st=stats.setdefault(key,[0,0,0])
        st[0]+=1
        if out is None: continue
        delta,slack,ratio,S=out
        if level=="Ando-Lin" and 16*(chi-1)*delta<=9*chi: continue
        st[1]+=1
        st[2]+=int(slack<0)
        if key not in worst or ratio>worst[key][0]:
            worst[key]=(ratio,w,out)
        if key not in near or slack<near[key][0]:
            near[key]=(slack,w,out)
for key,st in stats.items():
    print(key,"tested,eligible,fixed failures",st,
          "max error/budget ppm",int(worst[key][0]*10**6) if key in worst else None,
          "min normalized slack ppb",near[key][0]*10**9//1 if key in near else None)
print("logged (density, normalized slack, error/budget, S):",evaluate(base))
for level in ("density","Ando-Lin"):
    keys=[key for key in worst if key[1]==level]
    if keys:
        best=max((worst[key] for key in keys),key=lambda a:a[0])
        print(level,"most stressed weights and exact values:",best[1],best[2])
```
