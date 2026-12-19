```python
import base64, itertools as it, pathlib, struct, subprocess, tempfile, time, zlib
from collections import Counter
import networkx as nx

# Regenerate the catalogue with parent recipes so later runs need neither the
# filesystem from this run nor a graph generator. Include both Loupekine wirings.
def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip()

P = nx.petersen_graph()
F = nx.Graph()
for i in range(5):
    for j in (1, 2, 3):
        F.add_edge(4*i, 4*i+j)
        F.add_edge(4*i+j, 4*((i+1)%5)+(j if i<4 or j==1 else 5-j))
seeds = [P, F]
for cut in [((0,1),(2,3)), ((0,1),(7,9)), ((0,1),(2,7))]:
    A, B = P.copy(), P.copy()
    A.remove_edges_from(cut)
    B.remove_nodes_from((0,1))
    for perm in it.permutations((2,4,5,6)):
        H = nx.compose(A, nx.relabel_nodes(B, lambda x:x+10))
        H.add_edges_from((u,v+10) for u,v in zip(sum(cut,()),perm))
        seeds.append(H)
Q = P.copy()
Q.remove_nodes_from((0,1,2))
left, single, right = (4,5), 6, (3,7)
assert set((*left,single,*right)) == {v for v,d in Q.degree if d==2}
for twists in it.product(range(2),repeat=3):
    H = nx.Graph()
    for i in range(3):
        H.add_edges_from((10*i+u,10*i+v) for u,v in Q.edges)
        H.add_edge(30,10*i+single)
        for j in range(2):
            H.add_edge(10*i+right[j],10*((i+1)%3)+left[j^twists[i]])
    assert len(H)==22 and all(d==3 for _,d in H.degree)
    seeds.append(H)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
int ix(U x){return __builtin_ctz(x);}
int pc(U x){return __builtin_popcount(x);}
U B(int i){return U(1)<<i;}
struct G{
    int n=0;
    array<U,27>a{};
    void add(int i,int j){a[i]|=B(j);a[j]|=B(i);}
    void del(int i,int j){a[i]&=~B(j);a[j]&=~B(i);}
    auto edges()const{
        vector<pair<int,int>> e;
        for(int i=0;i<n;i++)for(U s=a[i]&~(B(i+1)-1);s;s&=s-1)e.emplace_back(i,ix(s));
        return e;
    }
    bool girth5()const{
        for(int i=0;i<n;i++){U seen=a[i];
            for(U s=a[i];s;s&=s-1){U t=a[ix(s)]&~B(i);if(t&seen)return false;seen|=t;}}
        return true;
    }
    bool matching(U rem,array<U,27>& m)const{
        if(!rem){
            U seen=0;
            for(int i=0;i<n;i++)if(!(B(i)&seen)){int u=i,k=0;U prev=0;
                do{seen|=B(u);++k;U next=a[u]&~(m[u]|prev);prev=B(u);u=ix(next);}while(u!=i);
                if(k&1)return false;}
            return true;
        }
        int v=-1,best=4;U o=0;
        for(U t=rem;t;t&=t-1){int i=ix(t);U p=rem&a[i];
            if(pc(p)<best){v=i;best=pc(p);o=p;if(best<=1)break;}}
        for(;o;o&=o-1){int u=ix(o);m[v]=B(u);m[u]=B(v);
            if(matching(rem^B(v)^B(u),m))return true;}
        return false;
    }
    bool class1()const{
        array<U,27> m{};int u=ix(a[0]);m[u]=1;m[0]=B(u);
        return matching((B(n)-1)^1^B(u),m);
    }
    bool cuts()const{
        int par[27]{},ord[27]{},tail=1;U seen=1;
        par[0]=-1;
        for(int i=0;i<tail;i++){int v=ord[i];
            for(U t=a[v]&~seen;t;t&=t-1){int u=ix(t);par[u]=v;ord[tail++]=u;seen|=B(u);}}
        if(tail!=n)return false;
        U acc[27]{};int tree[27]{},k=0;
        auto e=edges();vector<U> sig(e.size());
        for(int j=0;j<int(e.size());j++){auto [v,u]=e[j];
            if(par[v]==u)tree[v]=j;
            else if(par[u]==v)tree[u]=j;
            else {sig[j]=B(k++);acc[v]^=sig[j];acc[u]^=sig[j];}}
        for(int j=n-1;j;j--){int v=ord[j];sig[tree[v]]=acc[v];acc[par[v]]^=acc[v];}
        for(int i=0;i<int(e.size());i++){if(!sig[i])return false;
            for(int j=0;j<i;j++){if(sig[i]==sig[j])return false;
                for(int l=0;l<j;l++)if((sig[i]^sig[j])==sig[l]){
                    auto has=[&](int h,int v){return e[h].first==v||e[h].second==v;};
                    auto [x,y]=e[i];
                    if(!((has(j,x)&&has(l,x))||(has(j,y)&&has(l,y))))return false;}}}
        return true;
    }
    string g6(vector<int> ord={})const{
        if(ord.empty())for(int i=0;i<n;i++)ord.push_back(i);
        string s(1,char(63+n));int x=0,h=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            x=x*2+!!(a[ord[i]]&B(ord[j]));if(++h==6){s+=char(63+x);h=x=0;}}
        if(h)s+=char(63+(x<<(6-h)));return s;
    }
    string canon(vector<U> c)const{
        for(;;){
            bool ch=false;
            for(int j=0;j<int(c.size())&&!ch;j++)if(pc(c[j])>1){
                for(U h:c){U p[4]{};
                    for(U t=c[j];t;t&=t-1)p[pc(a[ix(t)]&h)]|=t&-t;
                    vector<U> spl;for(U u:p)if(u)spl.push_back(u);
                    if(spl.size()>1){c.erase(c.begin()+j);c.insert(c.begin()+j,spl.begin(),spl.end());ch=true;break;}
                }}
            if(!ch)break;
        }
        int j=-1,best=28;
        for(int i=0;i<int(c.size());i++)if(pc(c[i])>1&&pc(c[i])<best){best=pc(c[i]);j=i;}
        if(j==-1){vector<int> o;for(U u:c)o.push_back(ix(u));return g6(o);}
        U u=c[j];c.insert(c.begin()+j,0);string ans;
        for(U t=u;t;t&=t-1){c[j]=t&-t;c[j+1]=u^c[j];auto s=canon(c);if(ans.empty()||s<ans)ans=s;}
        return ans;
    }
};
vector<G> db;set<string> keys;
void offer(const G& g,int parent=-1,int kind=0,int x=0,int y=0,int z=0,int k=0){
    if(!g.girth5()||g.class1()||!g.cuts()||!keys.insert(g.canon({B(g.n)-1})).second)return;
    db.push_back(g);
    cout<<g.g6()<<" "<<parent<<" "<<kind<<" "<<x<<" "<<y<<" "<<z<<" "<<k<<"\n";
}
void mutate(int id,G g){
    int n=g.n;auto e=g.edges();
    for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){
        auto [a,b]=e[i];auto [c,d]=e[j];if(a==c||a==d||b==c||b==d)continue;
        G t=g;t.del(a,b);t.del(c,d);
        for(int k=0;k<2;k++){
            if(!((t.a[a]&B(c))||(t.a[b]&B(d)))){G q=t;q.add(a,c);q.add(b,d);offer(q,id,k,i,j);}
            swap(c,d);
        }
        if(n<26){t.n+=2;t.add(a,n);t.add(b,n);t.add(c,n+1);t.add(d,n+1);t.add(n,n+1);offer(t,id,2,i,j);}
    }
    if(n<26)for(int b=0;b<n;b++)for(U u=g.a[b];u;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
        int a=ix(u),c=ix(v);
        U out=(g.a[a]|g.a[b]|g.a[c])&~(B(a)|B(b)|B(c));
        if(pc(out)!=5)continue;
        vector<int> p;for(U t=out;t;t&=t-1)p.push_back(ix(t));
        G t=g;t.n+=2;
        for(int x:{a,b,c})for(U s=t.a[x];s;s&=s-1)t.del(x,ix(s));
        int cyc[5]={a,b,c,n,n+1};
        for(int j=0;j<5;j++)t.add(cyc[j],cyc[(j+1)%5]);
        int k=0;
        do{if(p[1]<p[4]){
            G q=t;for(int j=0;j<5;j++)q.add(cyc[j],p[j]);offer(q,id,3,a,b,c,k);
        }++k;}while(next_permutation(p.begin()+1,p.end()));
    }
}
int main(){
    string s;
    while(getline(cin,s))if(!s.empty()){
        G g;g.n=s[0]-63;int k=0;
        for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1)g.add(i,j);
        offer(g);
    }
    for(int i=0;i<int(db.size());i++)mutate(i,db[i]);
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    w = pathlib.Path(name)
    (w/"g.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","g.cpp","-o","g"],cwd=w,check=True)
    t = time.monotonic()
    rows = subprocess.run(["./g"],cwd=w,input=b"\n".join(map(g6,seeds))+b"\n",
                          capture_output=True,check=True,timeout=200).stdout.splitlines()
    print("Closure time",round(time.monotonic()-t,2),flush=True)

# Encode deltas directly rather than relying on a particular mutation
# implementation: order, parent index+1, then a parent-XOR row of six-bit words.
rows6, buf, roots = [], bytearray(), []
for row in rows:
    s, parent, *_ = row.split()
    parent = int(parent)
    old = rows6[parent][1:] if parent>=0 else b""
    n = s[0]-63
    buf.extend(struct.pack("<BH",n,parent+1))
    buf.extend((x-63)^((old[j]-63) if j<len(old) else 0) for j,x in enumerate(s[1:]))
    if parent<0:
        roots.append(s.decode())
    rows6.append(s)

def decode(buf):
    cats=[]
    i=0
    while i<len(buf):
        n,j=struct.unpack_from("<BH",buf,i)
        i+=3
        old=cats[j-1][1:] if j else b""
        m=(n*(n-1)//2+5)//6
        s=bytes([n+63])+bytes(63+(x^((old[k]-63) if k<len(old) else 0))
                              for k,x in enumerate(buf[i:i+m]))
        cats.append(s)
        i+=m
    assert i==len(buf)
    return cats

packed=base64.b64encode(zlib.compress(buf,9)).decode()
assert decode(zlib.decompress(base64.b64decode(packed)))==rows6
print("Order census:",sorted(Counter(s[0]-63 for s in rows6).items()),"roots:",roots,flush=True)
print("Parent-XOR catalogue length:",len(packed),flush=True)
# An even smaller self-contained catalogue uses the six mutation parameters.
recipes=bytearray()
for row in rows:
    s, *params=row.split()
    parent,kind,x,y,z,k=map(int,params)
    if parent<0:
        recipes.extend(b"\xff\xff"+s+b"\n")
    else:
        recipes.extend(struct.pack("<HBBB",parent,kind,x,y))
        if kind==3:
            recipes.extend((z,k))

def rebuild(data):
    pos=0
    graphs=[]
    while pos<len(data):
        parent,=struct.unpack_from("<H",data,pos); pos+=2
        if parent==65535:
            end=data.index(b"\n",pos)
            h=nx.from_graph6_bytes(data[pos:end])
            pos=end+1
        else:
            h=graphs[parent].copy()
            kind,x,y=data[pos:pos+3];pos+=3
            n=len(h)
            if kind<3:
                e=sorted(tuple(sorted(e)) for e in h.edges)
                (a,b),(c,d)=e[x],e[y]
                h.remove_edges_from(((a,b),(c,d)))
                if kind==1:
                    c,d=d,c
                h.add_edges_from(((a,c),(b,d)) if kind<2 else
                                 ((a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)))
            else:
                z,k=data[pos:pos+2];pos+=2
                cyc=(x,y,z,n,n+1)
                out=sorted(set.union(*(set(h[v]) for v in cyc[:3]))-set(cyc[:3]))
                q=(out[0],)+next(it.islice(it.permutations(out[1:]),k,None))
                h.remove_edges_from(list(h.edges(cyc[:3])))
                h.add_nodes_from((n,n+1))
                h.add_edges_from(zip(cyc,cyc[1:]+cyc[:1]))
                h.add_edges_from(zip(cyc,q))
        graphs.append(h)
    return graphs
# NetworkX can insert n+1 before n in principle; serialize in integer order.
def ordered6(h):
    j=nx.Graph()
    j.add_nodes_from(range(len(h)))
    j.add_edges_from(h.edges)
    return g6(j)
assert list(map(ordered6,rebuild(recipes)))==rows6
blob=base64.b64encode(zlib.compress(recipes,9)).decode()
print("Verified mutation catalogue length:",len(blob),"catalogue:",blob,flush=True)
```
