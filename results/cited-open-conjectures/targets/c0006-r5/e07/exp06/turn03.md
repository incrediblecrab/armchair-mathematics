```python
import itertools as I
import math
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

targets = [(27,12,136), (29,13,153), (30,13,171)]
cores, aut, profiles = [], [], defaultdict(set)

def compositions(n, k):
    for cuts in I.combinations(range(1,n), k-1):
        p = (0,) + cuts + (n,)
        yield tuple(b-a for a,b in zip(p,p[1:]))

def canonical(w, perms):
    return min(tuple(w[i] for i in p) for p in perms)

# Complete for roots of maximum degree sum having <=2 residual twin classes.
# No data from previous processes or paths is required.
for r in (1,2):
    for X in nx.graph_atlas_g():
        if len(X) != r: continue
        masks = [s for s in range(1,1<<r)
                 if not any((s>>i)&(s>>j)&1 for i,j in X.edges)]
        supp = [(0,)+s for k in range(len(masks)+1) for s in I.combinations(masks,k)
                if all(any(t>>i&1 for t in s) for i in range(r))]
        for A,B in I.combinations_with_replacement(supp,2):
            a0,b0 = r,r+len(A)
            H = nx.Graph(X)
            H.add_nodes_from(range(b0+len(B)))
            for off,side in [(a0,A),(b0,B)]:
                H.add_edges_from((off+j,i) for j,t in enumerate(side) for i in range(r) if t>>i&1)
            H.add_edges_from((a0+i,b0+j) for i,s in enumerate(A) for j,t in enumerate(B) if not s&t)
            if len({frozenset(H[i]) for i in H}) != len(H) or nx.diameter(H)>2: continue
            for ci,C in enumerate(cores):
                gm = nx.isomorphism.GraphMatcher(C,H)
                if gm.is_isomorphic(): break
            else:
                ci = len(cores)
                cores.append(H)
                aut.append([tuple(p[i] for i in H)
                            for p in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()])
                gm = nx.isomorphism.GraphMatcher(H,H)
                assert gm.is_isomorphic()
            perm = tuple(gm.mapping[i] for i in range(len(H)))
            inds = list(nx.find_cliques(nx.complement(H)))
            ns = [tuple(H[i]) for i in range(len(H))]
            es = list(H.edges)
            for n,ell,E in targets:
                D=ell-1
                for a in range(1,D+1):
                    for b in range(1,D+1):
                        if n*(a+b)<4*E: continue
                        for wx in compositions(n-a-b,r):
                            for wa in compositions(a,len(A)):
                                z = wx+wa
                                db = [sum(z[j] for j in ns[i]) for i in range(b0,len(H))]
                                if max(db)>D: continue
                                e0 = sum(z[i]*z[j] for i,j in es if i<b0 and j<b0)
                                if e0+b*max(db)<E: continue
                                for wb in compositions(b,len(B)):
                                    if e0+sum(u*v for u,v in zip(db,wb))<E: continue
                                    w=z+wb
                                    ds=[sum(w[j] for j in ni) for ni in ns]
                                    if any(ds[i]+ds[j]>a+b for i,j in es): continue
                                    if any(sum(w[i] for i in c)>D for c in inds): continue
                                    profiles[n,ci].add(canonical(tuple(w[i] for i in perm),aut[ci]))

print("rooted reconstruction, <=2 X twin classes; columns are N=27,29,30",flush=True)
for ci,C in enumerate(cores):
    print("core",ci,"red masks",[sum(1<<j for j in C[i]) for i in range(len(C))],
          "weighted isomorphism classes",[len(profiles[n,ci]) for n,_,_ in targets],flush=True)

# Try inherited orders only for graphs admitted by the reconstruction.
digits="37373737373764066666255225522525"
pairs="01 02 06 13 14 23 27 35 45 47 56 67".split()
eight=nx.Graph()
eight.add_nodes_from(range(8))
eight.add_edges_from(tuple(map(int,p)) for p in pairs)
five=nx.Graph()
five.add_nodes_from(range(5))
five.add_edges_from((i,(i+2)%5) for i in range(5))
def allowed(G,n):
    for ci,C in enumerate(cores):
        gm=nx.isomorphism.GraphMatcher(C,G)
        if gm.is_isomorphic():
            p=tuple(gm.mapping[i] for i in range(len(C)))
            return {tuple(w[q[p.index(i)]] for i in G)
                    for w in profiles[n,ci] for q in aut[ci]}
    return set()
def maxap(s,g):
    c=[1]*len(s); best=1
    for i in range(len(s)-1,-1,-1):
        row=1
        for j in range(i+1,len(s)):
            if not (g[s[i]]>>s[j]&1):
                l,h=1+c[j],1+row
                row=max(row,l); c[j]=max(c[j],h)
        best=max(best,row)
    return best
def certificate(s,g,ell):
    n=len(s)
    red=lambda i,j: (g[s[i]]>>s[j])&1
    tr=sum(red(i,j)*red(i,k)*red(j,k) for i,j,k in I.combinations(range(n),3))
    L={(i,j):1 for i,j in I.combinations(range(n),2) if not red(i,j)}
    R=L.copy(); counts={2:sum(L.values())}
    edges=list(L)
    for k in range(3,ell+1):
        L,R=({(i,j):sum(R.get((h,j),0) for h in range(i+1,j)) for i,j in edges},
             {(i,j):sum(L.get((i,h),0) for h in range(i+1,j)) for i,j in edges})
        counts[k]=sum(L.values())
    return n*(n-1)//2-len(edges),tr,counts[ell-1],counts[ell]
for G,seed,mode in [(eight,digits,"delete"),(five,"001010114414442423232323","double")]:
    g=[sum(1<<j for j in G[i]) for i in G]
    base=tuple(map(int,seed))
    for n,ell,_ in targets:
        ok=allowed(G,n)
        if not ok: continue
        if mode=="delete":
            def words(start,left,prefix):
                if not left:
                    yield prefix+base[start:]; return
                for i in range(start,len(base)-left+1):
                    if i>start and base[i]==base[i-1]: continue
                    yield from words(i+1,left-1,prefix+base[start:i])
            orders=words(0,len(base)-n,())
        else:
            runs=[(k,len(tuple(t))) for k,t in I.groupby(base)]
            def doubled():
                for p in I.combinations_with_replacement(range(len(runs)),n-len(base)):
                    c=Counter(p)
                    yield tuple(i for j,(i,b) in enumerate(runs) for _ in range(b+c[j]))
            orders=doubled()
        hist=Counter(); first=None
        for s in orders:
            if tuple(s.count(i) for i in G) not in ok: continue
            m=maxap(s,g); hist[m]+=1
            if m<ell and first is None: first=s
        print("inherited",mode,n,sorted(hist.items()),"first",
              None if first is None else ("".join(map(str,first)),certificate(first,g,ell)),
              flush=True)

src=r'''
#include <algorithm>
#include <cstdio>
#include <ctime>
#include <iostream>
using namespace std;
struct KC {int q,good[14],need[14];};
struct S {int c[31]; KC k[100];} st[31];
int N,D,V,adj[16],leftw[16],K[100],nk,word[31],nh[14],hs[14][4],future[14];
long long nodes; double limit; bool timed;
bool dfs(int m,int rem){
    if(m==N) return true;
    if((++nodes&65535)==0 && double(clock())/CLOCKS_PER_SEC>=limit){timed=true;return false;}
    int pos=N-1-m;
    S &p=st[m],&s=st[m+1];
    for(int opts=rem;opts;opts&=opts-1){
        int t=__builtin_ctz(opts),bit=1<<t,rr=leftw[t]==1?(rem^bit):rem;
        bool ok=true; int row=1;
        s.c[pos]=1;
        for(int j=pos+1;j<N;j++){
            int old=p.c[j]; s.c[j]=old;
            if(!(adj[t]>>word[j]&1)){
                s.c[j]=max(old,row+1);
                row=max(row,old+1);
                if(row>D || (s.c[j]>=D && (rr&~adj[word[j]]))){ok=false;break;}
            }
        }
        if(!ok) continue;
        for(int k=0;k<nk && ok;k++){
            KC &z=s.k[k]; z=p.k[k]; int q=z.q;
            if(K[k]&bit){
                --z.q;
                for(int j=0;j<nh[q];j++){
                    int h=hs[q][j]; z.good[h]|=adj[t];
                    if(!(future[q-1]>>h&1) && (z.need[h]&~z.good[h])){ok=false;break;}
                }
            }else if(!(z.good[q]&bit)){
                if(!(future[q]>>q&1) || !(rr&adj[t]&K[k])) ok=false;
                else z.need[q]|=bit;
            }
        }
        if(!ok) continue;
        --leftw[t]; word[pos]=t;
        if(dfs(m+1,rr)) return true;
        ++leftw[t]; if(timed) return false;
    }
    return false;
}
int main(){
    int ci;
    while(cin>>ci>>V>>N>>D){
        for(int i=0;i<V;i++) cin>>adj[i];
        for(int i=0;i<V;i++) cin>>leftw[i];
        cin>>nk; for(int i=0;i<nk;i++){cin>>K[i];st[0].k[i]=KC{};st[0].k[i].q=D;}
        int ms;cin>>ms;limit=double(clock())/CLOCKS_PER_SEC+ms/1000.;
        future[0]=0;
        for(int q=1;q<=D;q++){
            nh[q]=0;future[q]=future[q-1];
            for(int h=0;h<=D;h++){
                int sum=h+1+q+(q>h);
                if(sum==D+2 || sum==D+3){
                    hs[q][nh[q]++]=h;future[q]|=1<<h;
                }
            }
        }
        nodes=0;timed=false;bool hit=dfs(0,(1<<V)-1);
        cout<<ci<<" "<<(hit?"FOUND":timed?"PARTIAL":"EXCLUDED")<<" "<<nodes;
        if(hit){cout<<" ";for(int j=0;j<N;j++)cout<<char('A'+word[j]);}
        cout<<endl;
    }
}'''
jobs=[]; meta=[]
for ci,C in enumerate(cores):
    g=[sum(1<<j for j in C[i]) for i in range(len(C))]
    ind=list(nx.find_cliques(nx.complement(C)))
    for w in sorted(profiles[30,ci]):
        tight=[sum(1<<i for i in c) for c in ind if sum(w[i] for i in c)==12]
        jobs.append([ci,len(C),30,12,*g,*w,len(tight),*tight])
        meta.append((ci,w,g))
print("N=30 order jobs",len(jobs),flush=True)
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"o.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(p/"o.cc"),"-o",str(p/"o")],check=True)
    budget=min(25000,110000//max(1,len(jobs)))
    inp="".join(" ".join(map(str,j+[budget]))+"\n" for j in jobs)
    proc=subprocess.run([str(p/"o")],input=inp,text=True,capture_output=True,check=True,timeout=140)
    agg=Counter(); part=[]
    for (ci,w,g),line in zip(meta,proc.stdout.splitlines(),strict=True):
        _,status,nn,*word=line.split();agg[ci,status]+=1
        if status=="FOUND":
            s=[ord(c)-65 for c in word[0]]
            print("WITNESS red masks",g,"word",s,"certificate",certificate(s,g,13),flush=True)
        if status!="EXCLUDED" and len(part)<12: part.append((ci,w,status,nn))
    print("N=30 complete-order outcomes",sorted(agg.items()),"first non-exclusions",part)
```
