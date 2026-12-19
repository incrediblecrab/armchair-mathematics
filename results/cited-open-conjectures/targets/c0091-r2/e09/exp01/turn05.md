```python
import itertools, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
from functools import reduce

H = "300180603000000 1400a00300306d9eb 38e1c701f8f00000 14000a02d5035231c30 1dc03e01e87c05000000 181438e0c300d8f66c7c 1c1c38e18501b007dbf3 c18170afb57bb7a00382 1c1c30e1c70178f7f46c 1dc17d0bd85bc007dc78 c0dd45ee383a3f06d868 1dc1bb6df377def00000 d55dfdefe861fec00000 1c1df8efc0703f0703f3 1dc1f80ff871c7c71c70 c1ddc6cc3f7e1d37ec5c dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3"
def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
pms=[[states.index(canon([a for j in p for a in t[2*j:2*j+2]])) for t in states] for p in itertools.permutations(range(3))]
def orbit(m): return {sum(1<<j for i,j in enumerate(p) if m>>i&1) for p in pms}
fams=[orbit(int(x,16)) for x in H.split()]
mins=sorted(set.union(*fams),key=lambda m:(m.bit_count(),m))
assert len(mins)==55
bare=sum(1<<i for i,t in enumerate(states) if len(set(t[::2]))==1 and len(set(t[1::2]))==2)
print("bare",hex(bare),"minimal shore masks by # bare states",sorted(Counter((m&bare).bit_count() for m in mins).items()))
for m in map(lambda x:int(x,16),H.split()):
    print("orbit",hex(m),len(orbit(m)),"contains bare states", (bare&m).bit_count(),
          "3-label states",sum(1 for i,t in enumerate(states) if m>>i&1 and max(t)<=2))
# Compress differently: group oriented masks by shared signatures. A group
# intersection is a sufficient relation even when no catalogue shore equals it.
for threshold in (1,3,7,10):
    cls=mins[:]
    while True:
        candidates=[((a&b).bit_count(),-min(a.bit_count(),b.bit_count()),i,j) for i,a in enumerate(cls) for j,b in enumerate(cls[:i]) if (a&b).bit_count()>=threshold]
        if not candidates:break
        _,_,i,j=max(candidates)
        cls[j]&=cls[i];cls.pop(i)
    print("intersection cores",threshold,len(cls),[hex(m) for m in cls])
src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned __int128;using V=vector<int>;
int bit(int i){return 1<<i;}
U one(int i){return U(1)<<i;}
struct Mask{uint64_t l,h; bool hits(U t){return ((U(h)<<64|l)&t)!=0;}};
int lut[4096],ix[14][3],other[14][3],nb[14][3],order_[32],pre[32],col[32],g[32],n;
vector<pair<int,int>>last[32];vector<int>stars;
vector<U> opts;vector<array<int,6>>ports;U tab[87][87];
uint64_t leaves=0;
string norm(string s){int tab[12]={},k=0;for(char&x:s){int c=x-'0';if(!tab[c])tab[c]=++k;x='0'+tab[c]-1;}return s;}
void init(ifstream&in){
 map<string,int> ids;string s;for(int i=0;i<87;i++){in>>s;ids[s]=i;}
 for(int i=0;i<4096;i++){int j=i;s="000000";for(int z=5;z>=0;z--){s[z]+=j%4;j/=4;}
 auto it=ids.find(norm(s));lut[i]=it==ids.end()?-1:it->second;}
 while(in>>s){U m=0;for(char c:s)m=16*m+(c<='9'?c-'0':10+c-'a');opts.push_back(m);}
 vector<set<int>>a(14);auto ed=[&](int i,int j){a[i].insert(j);a[j].insert(i);};
 for(int i=0;i<7;i++){ed(i,(i+1)%7);ed(i,i+7);ed(i+7,7+(i+2)%7);}
 for(int i=0;i<14;i++)copy(a[i].begin(),a[i].end(),nb[i]);
}
void prep(int S){n=0;fill(g,g+32,0);stars.clear();ports.clear();for(int i=0;i<14;i++){bool cut=S&bit(i);for(int j=0;j<3;j++)ix[i][j]=cut?n+j:n;n+=cut?3:1;}
 for(int i=0;i<14;i++){array<int,6> p;int st=0;for(int j=0;j<3;j++){int u=nb[i][j],k=find(nb[u],nb[u]+3,i)-nb[u];
 int v=ix[i][j],z=other[i][j]=ix[u][k];g[v]|=bit(z);st|=bit(z);p[j*2]=v;p[2*j+1]=z;}
 if(S&bit(i))ports.push_back(p);else stars.push_back(st);}
 int used=0;for(int i=0;i<n;i++){int v=-1,score=-1000;for(int j=0;j<n;j++)if(!(bit(j)&used)){int s=10*__builtin_popcount(used&g[j])+__builtin_popcount(g[j]);for(int a:stars)if(a&bit(j)){int z=__builtin_popcount(a&used);s+=z==2?35:z==1?7:0;}if(s>score)score=s,v=j;}
 order_[i]=v;pre[v]=used&g[v];last[v].clear();for(int a:stars)if(a&bit(v)){int t=a&used;if(__builtin_popcount(t)==2){int j=__builtin_ctz(t);last[v].emplace_back(j,__builtin_ctz(t-bit(j)));}}used|=bit(v);}
}
void dfs(int i,int k){if(i==n){int t[3];for(int j=0;j<3;j++){int z=0;for(int v:ports[j])z=4*z+col[v];t[j]=lut[z];}tab[t[0]][t[1]]|=one(t[2]);leaves++;return;}
 int u=order_[i],a=bit(min(4,k+1))-1,m=pre[u];while(m){a&=~bit(col[__builtin_ctz(m)]);m&=m-1;}
 for(auto [v,z]:last[u]){int s=col[v],t=col[z];if(s==t)a&=~bit(s);else a&=bit(s)|bit(t);}
 while(a){int c=__builtin_ctz(a);a&=a-1;col[u]=c;dfs(i+1,max(k,c+1));}}
int main(){ifstream in("input");init(in);int s;ifstream ss("subs");
 while(ss>>s){prep(s);memset(tab,0,sizeof(tab));leaves=0;dfs(0,0);
 int words=0;for(auto&r:tab)for(U x:r)words+=__builtin_popcountll(x)+__builtin_popcountll(x>>64);
 int bad=0;array<int,3>first{};for(int i=0;i<int(opts.size());i++){U row[87]={};for(int a=0;a<87;a++)if(opts[i]&one(a))for(int b=0;b<87;b++)row[b]|=tab[a][b];
 for(int j=0;j<int(opts.size());j++){U sup=0;for(int b=0;b<87;b++)if(opts[j]&one(b))sup|=row[b];for(int k=0;k<int(opts.size());k++)if(!(sup&opts[k])){if(!bad)first={i,j,k};bad++;}}}
 cout<<s<<" "<<leaves<<" "<<words<<" "<<bad<<" "<<first[0]<<" "<<first[1]<<" "<<first[2]<<endl;}}
'''
def image(S,r,sign):
    return sum(1<<((v//7)*7+(sign*(v%7)+r)%7) for v in S)
subs=[sum(1<<v for v in S) for S in itertools.combinations(range(14),3)
      if sum(1<<v for v in S)==min(image(S,r,sign) for r in range(7) for sign in (-1,1))]
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"src.cpp").write_text(src)
    (p/"input").write_text("\n".join(["".join(map(str,t)) for t in states]+[format(m,"x") for m in mins]))
    (p/"subs").write_text("\n".join(map(str,subs)))
    subprocess.run(["g++","-std=c++17","-O3","src.cpp","-o","run"],cwd=p,check=True)
    t0=time.monotonic()
    res=subprocess.run(["./run"],cwd=p,check=True,capture_output=True,timeout=210,text=True)
    total=Counter();worst=None
    for line in res.stdout.splitlines():
        s,leaves,words,bad,i,j,k=map(int,line.split());S=tuple(v for v in range(14) if s>>v&1)
        os=len({image(S,r,sign) for r in range(7) for sign in (-1,1)})
        total.update(orbits=1,sets=os,leaves=leaves,words=words,bad=bad,labelled_bad=os*bad)
        if worst is None or words<worst[0]:worst=words,S
        if bad:print("uncovered",S,bad,*(hex(mins[q]) for q in (i,j,k)))
    print("triple projections",dict(total),"exact minimum projection size",worst,"seconds",round(time.monotonic()-t0,1),flush=True)

# For fixed ordered colours on the spokes, each cycle is a product of 12x12
# seam matrices. Try a robust (all choices allowed independently) constant
# spoke assignment on a fully replaced cycle, retaining only minimal products.
edges=list(itertools.permutations(range(4),2))
def trans(m,sp):
    return tuple(sum(1<<j for j,(b,y) in enumerate(edges)
                     if m>>states.index(canon((a,x,b,y,*sp)))&1) for x,a in edges)
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:sum(y.bit_count() for y in x)):
        if not any(all((a&b)==a for a,b in zip(u,x)) for u in ans):
            ans.append(x)
    return ans
initial=minimal(trans(m,(0,1)) for m in mins)
print("constant spoke (0,1): inclusion-minimal single-site matrices",len(initial),
      "sizes",Counter(sum(y.bit_count() for y in a) for a in initial))
def product(a,b):
    return tuple(reduce(int.__or__,(b[j] for j in range(12) if x>>j&1),0) for x in a)
P=initial
for n in range(2,8):
    if len(P)*len(initial)>20000:print("antichain cap",len(P));break
    P=minimal(product(a,b) for a in P for b in initial)
    print("constant spoke length",n,"minimal products",len(P),
          "zero product",any(not any(a) for a in P),
          "minimum trace",min(sum(x>>j&1 for j,x in enumerate(a)) for a in P),flush=True)
    if any(not any(a) for a in P):break
```
