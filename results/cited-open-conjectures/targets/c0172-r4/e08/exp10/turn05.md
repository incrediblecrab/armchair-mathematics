```python
# Enumerate the small 5-connected sphere parents, so the next transfer test
# need not depend on sampling parents or on a connectivity-preserving move set.
import base64, hashlib, shutil, subprocess, tempfile, time, zlib
from collections import Counter
from pathlib import Path
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using P=vector<int>;
using Regions=vector<P>;
int N, A[32]={};
map<string,int> parents;
int bit(int x){return 1<<x;}
int pc(int m){return __builtin_popcount((unsigned)m);}
int first(int m){assert(m);return __builtin_ctz((unsigned)m);}
void edge(int x,int y){A[x]^=bit(y); A[y]^=bit(x);}

// Each neighborhood is an induced cycle. A root, first neighbor, and
// direction determine a canonical BFS labeling of this rooted flag.
string flagcode(int n,int root,int a,int b){
    int id[32],q[32],fst[32],snd[32],tail=1;
    fill(id,id+n,-1); id[root]=0; q[0]=root; fst[root]=a; snd[root]=b;
    for(int k=0;k<tail;k++){
        int v=q[k],d=pc(A[v]),c[32]; c[0]=fst[v]; c[1]=snd[v];
        for(int j=2;j<d;j++){
            int m=A[v]&A[c[j-1]]&~bit(c[j-2]); assert(pc(m)==1);
            c[j]=first(m);
        }
        for(int j=0;j<d;j++) if(id[c[j]]<0){
            int w=c[j]; id[w]=tail; q[tail++]=w;
            fst[w]=v; snd[w]=c[(j+1)%d];
        }
    }
    assert(tail==n);
    string s(1,char(63+n)); int acc=0,k=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        acc=2*acc+!!(A[q[i]]&bit(q[j]));
        if(++k==6){s+=char(63+acc);k=acc=0;}
    }
    if(k)s+=char(63+(acc<<(6-k)));
    return s;
}
void save(int n){
    if(n!=N)return;
    for(int v=0;v<n;v++)for(int m=A[v];m;m&=m-1)
        if(pc(A[v]&A[first(m)])!=2)return;
    string best;
    for(int v=0;v<n;v++)if(pc(A[v])==5)
        for(int m=A[v];m;m&=m-1){
            int a=first(m);
            for(int t=A[v]&A[a];t;t&=t-1){
                string s=flagcode(n,v,a,first(t));
                if(best.empty()||s<best)best=s;
            }
        }
    assert(!best.empty()); parents[best]++;
}
void gen(int n,const Regions& reg){
    int live=0, excess=0;
    for(auto &p:reg)for(int v:p)live|=bit(v);
    for(int v=0;v<n;v++){
        int d=pc(A[v]); excess+=max(d-5,0);
        if(live&bit(v))continue;
        if(d<5)return;
        // A 5-connected sphere has no chordless 4-cycle. For a sealed
        // vertex v and nonneighbor w, distinct common neighbors must
        // already be adjacent: a later diagonal would separate a triangle at v.
        for(int w=0;w<n;w++)if(w!=v && !(A[v]&bit(w))){
            int m=A[v]&A[w];
            while(m){int x=first(m);m&=m-1;if(m&~A[x])return;}
        }
    }
    if(excess>N-12)return; // sum(deg-5) in the finished sphere
    if(reg.empty()){save(n);return;}
    // For each active vertex an old new neighbor must share a pending region.
    int co[32]={};
    for(auto &p:reg){
        int m=0;for(int u:p)m|=bit(u);
        for(int u:p)co[u]|=m;
    }
    for(int m=live;m;m&=m-1){
        int v=first(m);
        if(pc(A[v]|(co[v]&~bit(v)))+N-n<5)return;
    }
    int k=0;
    for(int i=1;i<(int)reg.size();i++)
        if(reg[i].size()<reg[k].size())k=i;
    P p=reg[k]; rotate(p.begin(),min_element(p.begin(),p.end()),p.end());
    Regions r=reg; r.erase(r.begin()+k);
    int h=p.size(),u=p[0],v=p[1];
    // Peel the unique face on the unfinished side of uv. Its third
    // vertex is either new or one of the other vertices of this polygon.
    if(n<N && h>=5){
        edge(u,n);edge(v,n);
        P s=p; s.insert(s.begin()+1,n); r.push_back(s);
        gen(n+1,r); r.pop_back();
        edge(u,n);edge(v,n);
    }
    for(int j=2;j<h;j++){
        int w=p[j]; bool uw=j<h-1, vw=j>2;
        if((uw&&(A[u]&bit(w)))||(vw&&(A[v]&bit(w))))continue;
        if(uw)edge(u,w);if(vw)edge(v,w);
        // Every newly created 3-cycle must be the peeled face or an
        // immediately triangular remaining region; otherwise it separates.
        bool ok=(!uw || !(A[u]&A[w]&~(bit(v)|(j==h-2?bit(p.back()):0))))
             && (!vw || !(A[v]&A[w]&~(bit(u)|(j==3?bit(p[2]):0))));
        if(ok){
            if(vw)r.emplace_back(p.begin()+1,p.begin()+j+1);
            if(uw){P s(p.begin()+j,p.end());s.push_back(u);r.push_back(s);}
            gen(n,r);
            if(uw)r.pop_back();if(vw)r.pop_back();
        }
        if(uw)edge(u,w);if(vw)edge(v,w);
    }
}
int main(int argc,char**argv){
    N=stoi(argv[1]);
    // Euler guarantees a degree-five root. Its five neighbors form an
    // induced cycle and leave one unexplored pentagonal disk.
    for(int i=0;i<5;i++){edge(0,1+i);edge(1+i,1+(i+1)%5);}
    gen(6,Regions{{1,2,3,4,5}});
    for(auto &t:parents)cout<<t.second<<" "<<t.first<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/'p.cpp').write_text(src)
    compiler=shutil.which('g++') or shutil.which('clang++')
    assert compiler, "no local C++ compiler"
    exe=str(path/'enumerate')
    subprocess.run([compiler,'-std=c++17','-O3',str(path/'p.cpp'),'-o',exe],check=True)
    records=[]
    end=time.monotonic()+120
    for n in range(12,21):
        try:
            cmd=subprocess.run([exe,str(n)],text=True,capture_output=True,check=True,
                               timeout=max(1,min(48,end-time.monotonic())))
        except subprocess.TimeoutExpired:
            print("Order",n,"not completed; excluded.",flush=True)
            break
        rooted=0
        for line in cmd.stdout.splitlines():
            freq,code=line.split()
            H=nx.from_graph6_bytes(code.encode())
            assert len(H)==n and len(H.edges)==3*n-6
            assert nx.check_planarity(H)[0] and nx.node_connectivity(H)==5
            rooted+=int(freq)
            records.append((n,int(freq),code))
        print("order, parents, rooted oriented flags:",n,
              sum(k==n for k,_,_ in records),rooted,flush=True)
    # Independent root multiplicity and deletion-orbit checks through 18.
    orb=Counter()
    for n,freq,code in records:
        if n>18:continue
        H=nx.from_graph6_bytes(code.encode())
        autos=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        R={v for v in H if H.degree(v)==5}
        assert freq*len(autos)==10*len(R)
        orb[n]+=sum(v==min(a[v] for a in autos) for v in R)
    print("degree-five deletion orbits through 18:",sorted(orb.items()))
    payload='\n'.join(c for n,f,c in records).encode()
    print("Canonical graph6 catalog, zlib/base85; SHA256",hashlib.sha256(payload).hexdigest())
    print(base64.b85encode(zlib.compress(payload,9)).decode())
```
