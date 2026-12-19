```python
import itertools, subprocess, tempfile
from pathlib import Path

old = """300180603000000 38e1c701f8f00000 1400a00300306d9eb 16fcb7e3f6ff00000 1db6edb76dff7ffff 1df6efb7edff00000 14000a02d5035231c30 19c07c01b6e3b36ffdf 1c00700387e07000000 1dc07e03b7e3f36fc7c dcd47caff7f47c00000 140c03015b06ebf0b7df 181438e0c300d8f66c7c 1c1c30e1c70178f7f46c 1c1c38e18501b007dbf3 1c1df8efc0703f0703f3 1cc03f01f83e07000000 1dc03e01e87c05000000 1dc17d0bd85bc007dc78 1dc1bb6df377def00000 1dc1c70ff87fc7c7ff8f 1dc1f80ff871c7c71c70 c0dd45ee383a3f06d868 c18170afb57bb7a00382 c1d9c70c3e7e1f35ac0c c1ddc6cc3f7e1d37ec5c d55dfdefe861fec00000 d5c1eb0f787fc7c7ffff dd55ffeddb67dfb66dff dd5dfdefed7a3f27dbfb dd9df8edb75bf0a7fdf3 dd9dfbedf85e3b06d868 ddd5fdaff87bf7c61be3 155c16f0b787fc7c5bfdf 19dc1fe07e87dc5c00383 1c1c1c70e387e07000000"""
crit = set(int(s,16) for s in """300180603000000 1400a00300306d9eb 1c1c38e18501b007dbf3 1dc03e01e87c05000000 1c00700387e07000000 1c1df8efc0703f0703f3""".split())
def canon(s):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in s)
def words(s=()):
    if len(s)==6: yield s;return
    for v in range(max(s,default=-1)+2):
        if len(s)%2==0 or v!=s[-1]:yield from words(s+(v,))
st=list(words());idx={s:i for i,s in enumerate(st)}
perm=list(itertools.permutations(range(3)))
trans=[[idx[canon(tuple(s[2*i+(j^r)] for i in p for j in (0,1)))] for s in st] for p in perm for r in (0,1)]
def tf(a,t):
    return sum(1<<j for i,j in enumerate(trans[t]) if a>>i&1)
def ori(a):return {tf(a,t) for t in range(0,12,2)}
def mins(masks):
    out=[]
    for a in sorted(set(masks),key=lambda a:(a.bit_count(),a)):
        if not any((a&b)==b for b in out):out.append(a)
    return out
old=[int(s,16) for s in old.split()]
generic=set.union(*(ori(a) for a in old if a not in crit))
seed=set.union(*(ori(a) for a in old))
base=sorted(mins(seed))
print("Oriented seed bounds, generic bounds and lower-only minimal bounds:",len(seed),len(generic),len(base),flush=True)
ed=list(itertools.permutations(range(4),2));ex={v:i for i,v in enumerate(ed)}
tab=[idx[canon(ed[x]+ed[i][::-1]+ed[j])] for x,i,j in itertools.product(range(12),repeat=3)]
out=[(k,ex[s[2:4]],ex[s[4:]]) for k,s in enumerate(st) if max(s)<4]
driver=r'''
#include <bits/stdc++.h>
using namespace std;
using L=uint64_t;using M=__uint128_t;
M readhex(string s){M x=0;for(char c:s)x=x*16+(c<'a'?c-'0':c-'a'+10);return x;}
string hx(M x){string s;do{s+="0123456789abcdef"[int(x&15)];x>>=4;}while(x);reverse(s.begin(),s.end());return s;}
struct H {size_t operator()(M x)const{return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ull);}};
using Mat=array<uint16_t,12>;
struct Pack{L a[3]{};void row(int r,L x){a[r/4]|=x<<(16*(r%4));}
 bool hit(const Pack&b)const{return (a[0]&b.a[0])|(a[1]&b.a[1])|(a[2]&b.a[2]);}};
struct Type{Mat d[12]{};Pack trans[12];};
int main(){
 int n;cin>>n;vector<M> ms(n);for(auto&a:ms){string s;cin>>s;a=readhex(s);}
 int tab[12][12][12];for(auto&x:tab)for(auto&i:x)for(auto&j:i)cin>>j;
 int q;cin>>q;vector<array<int,3>>out(q);for(auto&v:out)for(int&x:v)cin>>x;
 vector<Type>T(n);
 for(int k=0;k<n;k++)for(int x=0;x<12;x++)for(int i=0;i<12;i++){
  int row=0;for(int j=0;j<12;j++)if(ms[k]>>tab[x][i][j]&1){
   T[k].d[x][i]|=1<<j;T[k].trans[x].row(j,1u<<i);}
 }
 unordered_map<M,array<int,3>,H> seen;long long empty=0;int low=100,high=0;
 for(int a=0;a<n;a++)for(int b=0;b<n;b++){
  Pack P[12];for(int y=0;y<12;y++)for(int i=0;i<12;i++){
   int row=0;for(int h=T[a].d[0][i];h;h&=h-1)row|=T[b].d[y][__builtin_ctz(h)];
   P[y].row(i,row);}
  for(int c=0;c<n;c++){M m=0;
   for(auto [k,y,z]:out)if(P[y].hit(T[c].trans[z]))m|=M(1)<<k;
   seen.emplace(m,array<int,3>{a,b,c});
   if(!m)empty++;
  }}
 vector<M> keys,mins;for(auto&kv:seen)keys.push_back(kv.first);
 sort(keys.begin(),keys.end());for(M a:keys){
  int sz=__builtin_popcountll(L(a))+__builtin_popcountll(L(a>>64));low=min(low,sz);high=max(high,sz);
  bool ok=true;for(M b:mins)if(!(b&~a)){ok=false;break;}if(ok)mins.push_back(a);}
 cout<<"triples "<<1LL*n*n*n<<" distinct ordered output masks "<<seen.size()<<" cardinalities "<<low<<".."<<high<<" empties "<<empty<<" oriented minima "<<mins.size()<<"\n";
 for(M a:mins){cout<<hx(a);for(int i:seen[a])cout<<" "<<hx(ms[i]);cout<<"\n";}
}
'''
with tempfile.TemporaryDirectory() as wd:
    w=Path(wd);(w/"tri.cpp").write_text(driver)
    subprocess.run(["g++","-O3","-std=c++17","tri.cpp","-o","tri"],cwd=w,check=True)
    def triangles(base):
        data=f"{len(base)}\n"+" ".join(f"{a:x}" for a in base)+"\n"+" ".join(map(str,tab))+f"\n{len(out)}\n"+"\n".join(" ".join(map(str,t)) for t in out)
        txt=subprocess.run(["./tri"],cwd=w,input=data,capture_output=True,text=True,check=True,timeout=245).stdout.splitlines()
        print(txt[0],flush=True)
        return {int(line.split()[0],16):tuple(int(s,16) for s in line.split()[1:]) for line in txt[1:]}
    alltri={}
    for depth in range(1,9):
        nxt=triangles(base);alltri.update(nxt)
        nb=sorted(mins(seed|set(nxt)))
        print("depth",depth,"minimal seeds-or-products",len(nb),"new up to permutation",len({min(ori(a)) for a in set(nb)-set(base)}),flush=True)
        if nb==base:break
        base=nb
    mt=mins(alltri)
    canonical=sorted({min(ori(a)) for a in mt})
    print("Triangle minima across depths, modulo port order:",len(canonical))
    for a in canonical:
        clashes=[f"{min(ori(b)):x}" for b in base if not(a&tf(b,1))]
        print(f"{a:x}","from","/".join(f"{x:x}" for x in alltri[a]),"dominated by generic",any((b&~a)==0 for b in generic),"disjoint partners",sorted(set(clashes)))
```
