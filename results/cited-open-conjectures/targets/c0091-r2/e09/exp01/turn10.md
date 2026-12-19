```python
import itertools, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)

G=nx.Graph()
for i in range(7):
    G.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
A=[0,1,2,9,7]
B=[5,4,3,10,12]
C=[13,6,8,11]
assert set(A+B+C)==set(G) and all(G.has_edge(x[i],x[i-1]) for x in (A,B) for i in range(5))
print("partition into pentagons and claw",A,B,C,"crossing edges",
      [(u,v) for u,v in G.edges if not any(u in x and v in x for x in (A,B,C))],flush=True)

D=list(itertools.permutations(range(4),2));di={d:i for i,d in enumerate(D)}
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
opts=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
def wcanon(w):
    t=canon(tuple(c for j in w for c in D[j]))
    return tuple(di[t[i:i+2]] for i in range(0,len(t),2))
words=sorted({wcanon(w) for w in itertools.product(range(12),repeat=5)})
print("canonical pentagon cut assignments",len(words),flush=True)

src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using L=uint64_t;using M=array<U,12>;using F=vector<L>;using V=vector<int>;
M T[12][8];int rev_[12],aa[32768],bb[32768],W,N;
M prod(const M&a,const M&b){M r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
M trans(const M&a){M b{};for(int i=0;i<12;i++){int t=a[i];while(t){b[__builtin_ctz(t)]|=1<<i;t&=t-1;}}return b;}
bool hit(const M&a,const M&bt){for(int i=0;i<12;i++)if(a[i]&bt[i])return true;return false;}
using P2=array<M,64>;using P3=array<M,512>;
map<array<int,2>,P2> two_;
const P2&two(int a,int b){auto [it,fresh]=two_.try_emplace({a,b});if(fresh)for(int i=0;i<8;i++)for(int j=0;j<8;j++)it->second[8*i+j]=prod(T[a][i],T[b][j]);return it->second;}
map<array<int,3>,P3> three_;
const P3&three(int a,int b,int c){auto [it,fresh]=three_.try_emplace({a,b,c});if(fresh){auto&x=two(a,b);for(int i=0;i<64;i++)for(int j=0;j<8;j++)it->second[8*i+j]=trans(prod(x[i],T[c][j]));}return it->second;}
vector<F> P;
int count_(const F&a){int k=0;for(auto u:a)k+=__builtin_popcountll(u);return k;}
int cross(const F&a,const F&b){int k=0;for(int i=0;i<N;i++)k+=__builtin_popcountll(a[i]&b[i]);return k;}
F inter(const F&a,const F&b){F r=a;for(int i=0;i<N;i++)r[i]&=b[i];return r;}
struct Group{F mask;V rows;};
vector<Group> groups;
void cluster(const V&rows,int thresh){F joint=P[rows[0]];for(int r:rows)for(int i=0;i<N;i++)joint[i]&=P[r][i];if(rows.size()==1||count_(joint)>=thresh){groups.push_back({move(joint),rows});return;}
 // Bisect on a cut assignment with balanced support, from a reproducible sample.
 int best=-1,score=0;for(int j=0;j<157;j++){int w=(j*6637+rows[0]*193)%W,n=0;for(int r:rows)n+=(P[r][w/64]>>(w%64))&1;int s=min<int>(n,rows.size()-n);if(s>score)score=s,best=w;}
 if(best<0){for(int w=0;w<W;w++){bool a=false,b=false;for(int r:rows){if((P[r][w/64]>>(w%64))&1)a=true;else b=true;if(a&&b)break;}if(a&&b){best=w;break;}}}
 if(best<0){groups.push_back({move(joint),rows});return;}V a,b;for(int r:rows)(((P[r][best/64]>>(best%64))&1)?a:b).push_back(r);cluster(a,thresh);cluster(b,thresh);}
int main(){ifstream f("tables");for(auto&j:rev_)f>>j;for(int m=0;m<8;m++)for(int i=0;i<12;i++)for(int j=0;j<12;j++)for(int k=0;k<12;k++){int t;f>>t;if(t)T[k][m][rev_[i]]|=1<<j;}
 ifstream wf("words");vector<array<int,5>>words;array<int,5> w;while(wf>>w[0]){for(int j=1;j<5;j++)wf>>w[j];words.push_back(w);}W=words.size();N=(W+63)/64;P.assign(32768,F(N));
 for(int h=0;h<W;h++){auto w=words[h];auto&a=two(w[0],w[1]);auto&b=three(w[2],w[3],w[4]);int n=0;for(auto&x:a)for(auto&y:b){if(hit(x,y))P[n][h/64]|=1ULL<<(h%64);n++;}}
 map<int,vector<int>>classes;V all,sz;for(int r=0;r<32768;r++){int v=r,cl=0,t=0;for(int j=0;j<5;j++){int x=v%8;v/=8;cl+=((x==0)?0:(x==1)?1:2)*(int)pow(3,j);t+=(x>=2);}classes[cl].push_back(r);all.push_back(r);sz.push_back(count_(P[r]));}
 sort(sz.begin(),sz.end());cout<<"pentagon projection min/median/max "<<sz.front()<<" "<<sz[16384]<<" "<<sz.back()<<endl;
 for(int thr:{1,8,32,128}){groups.clear();for(auto&[c,rs]:classes)cluster(rs,thr);int sm=1000000,lg=0,smin=W,smax=0;for(auto&g:groups){sm=min<int>(sm,g.rows.size());lg=max<int>(lg,g.rows.size());smin=min(smin,count_(g.mask));smax=max(smax,count_(g.mask));}cout<<"type-stratified threshold "<<thr<<" groups "<<groups.size()<<" group sizes "<<sm<<":"<<lg<<" common states "<<smin<<":"<<smax<<endl;}
 ofstream out("proj",ios::binary);for(auto&r:P)out.write((char*)r.data(),N*8);
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","s.cpp","-o","run"],cwd=p,check=True)
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
    with (p/"tables").open("w") as f:
        print(*(di[d[::-1]] for d in D),file=f)
        for m in opts:
            print(*(int(bool(m&(1<<ids[canon(e1+e2+e3)]))) for e1,e2,e3 in itertools.product(D,repeat=3)),file=f)
    subprocess.run(["./run"],cwd=p,check=True,timeout=140)
    # Pin all four claw vertex colours (unreplaced claw). Enumerate the seam
    # assignments, then intersect each pentagon projection with this exact
    # binary join. This is a genuine mixed-shore check on up to ten sites.
    import numpy as np
    from scipy.sparse import coo_matrix
    from functools import lru_cache
    rev=[di[t[::-1]] for t in D];wid={w:i for i,w in enumerate(words)}
    ex=lambda P:[next(v for v in G[u] if v not in P) for u in P]
    ea,eb=ex(A),ex(B)
    @lru_cache(maxsize=None)
    def ix(w):return wid[wcanon(w)]
    pairs=set()
    # With the centre pinned to zero there are two leaf colours; normalize
    # the ordered triple by introduction order. For each leaf, the pair of
    # incoming colours together with zero must use precisely two colours.
    for vc in itertools.product(range(1,3),repeat=3):
        if len(set(vc))!=2 or canon((0,*vc))!=(0,*vc):continue
        pos={v:i for i,v in enumerate(C[1:])}
        choices=[[(i,j) for i,j in itertools.product(range(4),repeat=2) if c not in (i,j) and len({0,i,j})==2] for c in vc]
        for incoming in itertools.product(*choices):
            a=[None]*5;b=[None]*5
            for P,e,s,q in [(A,ea,a,0),(B,eb,b,1)]:
                for j,u in enumerate(e):
                    if u in pos:
                        h=pos[u];s[j]=di[incoming[h][q],vc[h]]
            bridges=[(j,B.index(u)) for j,u in enumerate(ea) if u in B]
            for z in itertools.product(range(12),repeat=len(bridges)):
                for (i,j),v in zip(bridges,z):a[i]=v;b[j]=rev[v]
                pairs.add((ix(tuple(a)),ix(tuple(b))))
    print("ordered pentagon-word pairs delivered by bare claw and two bridges",len(pairs),flush=True)
    L=len(words);N=(L+63)//64
    raw=np.memmap(p/"proj",mode="r",dtype="<u8",shape=(32768,N))
    # Start with exactly the 32 binary patterns plus all 1056 patterns
    # with at most two non-bare sites, and the 3+ non-bare patterns using
    # just a single non-bare core. All four blocks are checked from exact
    # projections; a successful weaker-core check certifies its supersets.
    cfg=[r for r,t in enumerate(itertools.product(range(8),repeat=5))
         if sum(i!=0 for i in t)<=2 or len(set(t)-{0})<=1]
    aa,bb=map(np.array,zip(*pairs))
    J=coo_matrix((np.ones(len(aa),dtype=np.int32),(aa,bb)),shape=(L,L)).tocsr()
    Q=np.unpackbits(np.asarray(raw[cfg]).view(np.uint8),axis=1,bitorder="little")[:,:L]
    near=J @ Q.T.astype(np.int32)
    # Bit-pack before pairwise intersection; counting only reaches decisions.
    def big(row):return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
    am=list(map(big,Q));bm=list(map(big,(near>0).T))
    bad=[];mn=L;hist=Counter()
    for i,a in enumerate(am):
        for j,b in enumerate(bm):
            n=(a&b).bit_count()
            if not n:bad.append((cfg[i],cfg[j]))
            else:mn=min(mn,n)
    print("bare claw, mixed pentagons: half choices",len(cfg),"tested",len(cfg)**2,
          "zero matches",len(bad),"first zero matches",bad[:15],
          "minimum positive number of distinct first-pentagon states",mn,flush=True)
```
