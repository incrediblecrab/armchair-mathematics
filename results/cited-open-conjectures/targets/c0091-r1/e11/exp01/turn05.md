```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx
import numpy as np

# Reverse the word: a bad table lists exactly the left signatures from
# which this particular suffix cannot close. Smaller bad tables are safer.
pairs = list(it.permutations(range(4), 2))
P = np.array(pairs, np.int32)
pd = np.full((4,4), -1, np.int32)
for k,(a,b) in enumerate(pairs):
    pd[a,b] = k
pw = 12**np.arange(4,-1,-1,dtype=np.int32)
z = np.arange(12**5,dtype=np.int32)
dig = ((z[:,None]//pw)%12).astype(np.int32)
sw = [0,1,3,2]
rep,rank = np.unique(np.minimum(z,pd[[sw[a] for a,b in pairs],[sw[b] for a,b in pairs]][dig]@pw),return_inverse=True)
rank = rank.astype(np.int32)
row = np.column_stack((np.zeros(len(rep),np.int32),dig[rep]))
norm = []
for a,b in pairs:
    o = [a,b]+sorted(set(range(4))-{a,b})
    norm.append([pd[o.index(x),o.index(y)] for x,y in pairs])
norm = np.array(norm,np.int32)
def orb(d):
    return rank[norm[d[..., :1],d][...,1:]@pw]
N=len(row)
assert N==124432 and np.array_equal(orb(row),np.arange(N))
al = np.array([[x for x in range(4) if x not in p] for p in pairs],np.int32)
ij = list(it.combinations(range(6),2))

# By the preceding invariant and word reversal only J/J, J/PT and PT/PT
# remain. The three listed representatives exhaust their port-order types.
J=nx.Graph()
for v in [(0,1,2),(5,8,9),(3,6,4,7)]:
    nx.add_cycle(J,v)
es=[(0,3),(1,4),(2,5),(6,8),(7,9)]
J.add_edges_from(es)
G=[]
for cut in [(0,1,3),(0,2,3)]:
    q=J.copy()
    q.remove_edges_from(es[i] for i in cut)
    G.append(q)
q=nx.cycle_graph(5)
nx.add_cycle(q,[5,6,7])
q.add_edge(0,5)
G.append(q)
def signatures(g):
    n=len(g)
    adj=[list(g[v]) for v in range(n)]
    ports=[v for v in range(n) if len(adj[v])==2]
    tri=[s for s in adj if len(s)==3]
    checks=[[s for s in tri if max(s)==v] for v in range(n)]
    c=[-1]*n
    sig=set()
    def f(v,hi):
        if v==n:
            t=[]
            for j in ports:
                a,b=(c[k] for k in adj[j])
                t.append(pd[c[j],a if a==b else 6-a-b-c[j]])
            sig.add(tuple(t))
            return
        for x in range(min(4,hi+2)):
            if any(k<v and c[k]==x for k in adj[v]):
                continue
            c[v]=x
            if all(len({c[k] for k in s})==2 for s in checks[v]):
                f(v+1,max(hi,x))
    f(0,-1)
    return np.unique(orb(np.array(sorted(sig),np.int32)))
S=[signatures(g) for g in G]
assert list(map(len,S))==[217,224,80]
actual=pd[P[:,0,None],al]
box=np.array([orb(actual[row,np.array(b)[None,:]]) for b in it.product(range(2),repeat=6)])
rev=orb(pd[P[row,1],P[row,0]])
bads=[]
for s in S:
    t=np.zeros(N,bool)
    t[rev[box[:,s].ravel()]]=True
    bads.append(~t[box].any(axis=0))
assert [int(b.sum()) for b in bads]==[22629,25385,39452]
perms=list(it.permutations(range(6)))
badorders=[]; leftorders=[]; who=[]; bseen=set(); lseen=set()
# Generate all orientations using only five full-size index maps.
sm=[]
for i in range(5):
    p=list(range(6));p[i],p[i+1]=p[i+1],p[i]
    sm.append(orb(row[:,p]))
def pack(b):
    return np.packbits(np.pad(b,(0,(-N)%64)),bitorder="little").tobytes()
for h,b in enumerate(bads):
    stack=[(np.arange(N,dtype=np.int32),tuple(range(6)))]
    visited=set()
    while stack:
        act,p=stack.pop()
        if p in visited:continue
        visited.add(p)
        key=pack(b[act])
        if key not in bseen:
            bseen.add(key);badorders.append(key)
        ls=np.sort(np.flatnonzero(np.isin(act,S[h]))).astype(np.int32)
        key=ls.tobytes()
        if key not in lseen:
            lseen.add(key);leftorders.append(ls);who.append((h,p))
        for i in range(5):
            pp=list(p);pp[i],pp[i+1]=pp[i+1],pp[i];pp=tuple(pp)
            if pp not in visited:stack.append((sm[i][act],pp))
assert len(badorders)==len(leftorders)==450
del box
succ=np.full((15,N,4),N,np.int32)
for r,(i,j) in enumerate(ij):
    for k,(u,v) in enumerate(it.product(range(2),repeat=2)):
        a,c=P[row[:,i],0],P[row[:,j],0]
        b,d=al[row[:,i],u],al[row[:,j],v]
        ok=b!=d
        q=row[ok].copy()
        q[:,i]=pd[b[ok],np.where(a==d,d,6-b-a-d)[ok]]
        q[:,j]=pd[d[ok],np.where(c==b,b,6-d-c-b)[ok]]
        succ[r,ok,k]=orb(q)
assert (succ<N).sum(axis=2).min()==2

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
constexpr int N=124432,W=(N+63)/64,K=450;
using B=array<U,W>;using P=array<int,4>;
vector<B> seeds(K),bases(3);
vector<vector<int>> lefts(K);
vector<P> su[15];
struct Node{B b;int h,parent,r,depth,sz;};
vector<Node> nd;
vector<int> bysize;
unsigned char unpacked[W*64+1],lookup[256][8];
array<U,8> inv[N];
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
vector<int> permid;
bool sub(const B&a,const B&b){for(int i=0;i<W;i++)if(a[i]&~b[i])return false;return true;}
int sz(const B&a){int n=0;for(U u:a)n+=__builtin_popcountll(u);return n;}
bool bit(const B&a,int j){return a[j/64]>>(j%64)&1;}
bool inseed(const B &a){
    array<U,8> x; x.fill(~0ULL); x[7]=3;
    int seen=0;
    for(int j:permid)if(bit(a,j)){
        U m=0;for(int i=0;i<8;i++){x[i]&=inv[j][i];m|=x[i];}
        if(!m)return false;
        if(++seen==22)break;
    }
    for(int k=0;k<8;k++)for(U u=x[k];u;u&=u-1)
        if(sub(a,seeds[k*64+__builtin_ctzll(u)]))return true;
    return false;
}
void unpack(const B &b){
    auto p=(const unsigned char*)b.data();
    for(int i=0;i<W*8;i++)memcpy(unpacked+8*i,lookup[p[i]],8);
    unpacked[N]=1;
}
B pre(int r){
    B b{};auto o=(unsigned char*)b.data();
    auto p=su[r].data();
    for(int i=0;i<N/8;i++){
        unsigned z=0;
        for(int j=0;j<8;j++,p++)z|=unsigned(unpacked[(*p)[0]]&unpacked[(*p)[1]]&unpacked[(*p)[2]]&unpacked[(*p)[3]])<<j;
        o[i]=z;
    }
    return b;
}
void word(int k){if(nd[k].parent<0){cout<<" | right "<<nd[k].h;return;}
    cout<<" "<<nd[k].r;word(nd[k].parent);}
int main(int argc,char**argv){
    ifstream f(argv[1],ios::binary);
    auto read=[&](auto &v){f.read((char*)v.data(),v.size()*sizeof(v[0]));};
    read(seeds);read(bases);
    for(auto &s:lefts){int n;f.read((char*)&n,4);s.resize(n);read(s);}
    for(auto &s:su){s.resize(N);read(s);}assert(f.good());
    for(int q=0;q<N;q++)for(int k=0;k<K;k++)if(bit(seeds[k],q))inv[q][k/64]|=1ULL<<(k%64);
    permid.resize(N);iota(permid.begin(),permid.end(),0);
    sort(permid.begin(),permid.end(),[](int a,int b){return mix(a)<mix(b);});
    for(int i=0;i<256;i++)for(int j=0;j<8;j++)lookup[i][j]=(i>>j)&1;
    auto start=chrono::steady_clock::now();auto time=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int h=0;h<3;h++)nd.push_back({bases[h],h,-1,-1,0,sz(bases[h])});
    int old=-1,from=0,empt=0,seed=0,inc=0,total=0;
    long long close=0;
    for(int k=0;k<(int)nd.size();k++){
        int d=nd[k].depth,h=nd[k].h;
        if(d!=old){
            if(old>=0)cout<<"depth "<<old<<" expanded "<<k-from<<" queued "<<nd.size()-k
                <<" cumulative empty/seed/earlier "<<empt<<"/"<<seed<<"/"<<inc<<" genuine left tests "<<close<<endl;
            old=d;from=k;
        }
        if(time()>245||nd.size()>16000){
            cout<<"LIMIT expanded "<<k<<" queued "<<nd.size()-k<<" depth "<<d<<" edges "<<total
                <<" empty/seed/earlier "<<empt<<"/"<<seed<<"/"<<inc<<" genuine left tests "<<close<<endl;
            map<int,pair<int,int>> range;
            for(int j=k;j<(int)nd.size();j++){
                auto &e=range[nd[j].h];if(!e.first)e.first=N;
                e.first=min(e.first,nd[j].sz);e.second=max(e.second,nd[j].sz);
            }
            for(auto [h,p]:range)cout<<"queued right "<<h<<" bad sizes "<<p.first<<".."<<p.second<<endl;
            return 0;
        }
        if(d==0)for(int j=0;j<K;j++){close++;bool ok=false;for(int t:lefts[j])if(!bit(nd[k].b,t)){ok=true;break;}assert(ok);}
        unpack(nd[k].b);
        for(int r=0;r<15;r++){
            B y=pre(r);int n=sz(y);total++;
            if(!n){empt++;continue;}
            if(inseed(y)){seed++;continue;}
            bool yes=false;
            for(int j:bysize)if(nd[j].sz>=n&&sub(y,nd[j].b)){yes=true;break;}
            if(yes){inc++;continue;}
            for(int j=0;j<K;j++){
                close++;bool ok=false;for(int t:lefts[j])if(!bit(y,t)){ok=true;break;}
                if(!ok){cout<<"FAILED left-order "<<j<<" rungs "<<r;word(k);cout<<endl;return 0;}
            }
            bysize.push_back(nd.size());nd.push_back({y,h,k,r,d+1,n});
        }
    }
    cout<<"SATURATED expanded "<<nd.size()<<" depth "<<old<<" edges "<<total
        <<" empty/seed/earlier "<<empt<<"/"<<seed<<"/"<<inc<<" genuine left tests "<<close
        <<" seconds "<<time()<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/'s.cpp').write_text(src)
    with (path/'data').open('wb') as f:
        for b in badorders:f.write(b)
        for b in bads:f.write(pack(b))
        for s in leftorders:
            np.array([len(s)],np.int32).tofile(f);s.tofile(f)
        succ.tofile(f)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",str(path/'s.cpp'),"-o",str(path/'s')],check=True)
    out=subprocess.run([str(path/'s'),str(path/'data')],text=True,stdout=subprocess.PIPE,check=True)
    print(out.stdout,flush=True)
    for line in out.stdout.splitlines():
        if line.startswith("FAILED"):
            print("left shore class and port order:",who[int(line.split()[2])],"rung IDs index",ij)
```
