```python
import itertools, subprocess, tempfile, time
from pathlib import Path
from collections import Counter

H = "300180603000000 1400a00300306d9eb 38e1c701f8f00000 14000a02d5035231c30 1dc03e01e87c05000000 181438e0c300d8f66c7c 1c1c38e18501b007dbf3 c18170afb57bb7a00382 1c1c30e1c70178f7f46c 1dc17d0bd85bc007dc78 c0dd45ee383a3f06d868 1dc1bb6df377def00000 d55dfdefe861fec00000 1c1df8efc0703f0703f3 1dc1f80ff871c7c71c70 c1ddc6cc3f7e1d37ec5c dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3"
def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
pm=[[ids[canon([a for j in p for a in t[2*j:2*j+2]])] for t in states] for p in itertools.permutations(range(3))]
mins=sorted({sum(1<<j for i,j in enumerate(p) if m>>i&1) for m in (int(x,16) for x in H.split()) for p in pm},key=lambda m:(m.bit_count(),m))
assert len(mins)==55
# F_2^2 colours: edge differences are XOR. At fixed differences, mod
# translation, the three own end colours have the form (0,a,b).
for D in [(1,1,1),(1,1,2),(1,2,1),(2,1,1),(1,2,3)]:
    A=[]
    for m in mins:
        offsets=0
        for a,b in itertools.product(range(4),repeat=2):
            t=(0,D[0],a,a^D[1],b,b^D[2])
            if m>>ids[canon(t)]&1:offsets|=1<<(4*a+b)
        A.append(offsets)
    print("differences",D,"offset counts",sorted(Counter(x.bit_count() for x in A).items()),
          "distinct inclusion-minimal offset sets", [hex(x) for x in sorted(set(A)) if not any(z!=x and x&z==z for z in A)],flush=True)

src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using V=vector<int>;
using Big=unsigned __int128;
U bit(int i){return U(1)<<i;}int ct(U u){return __builtin_ctzll(u);}int pop(U u){return __builtin_popcountll(u);}
int nb[14][3],ix[14][3],n,k,M,ord_[42],rank_[42],col[42],len[6],idx_[6],wanted[6],leaf[6],sid[4096],saved[42];
U g[42],pre[42],cover[87],prefix_[6][5461],ALL;
vector<Big> masks;
vector<array<int,6>> ports;vector<U>stars;
vector<pair<int,int>>last[42];V incident[42];
U rng=12345;U next_(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
string norm(string s){int tab[16]={},k=0;for(char&x:s){int c=x-'0';if(!tab[c])tab[c]=++k;x='0'+tab[c]-1;}return s;}
void init(){map<string,int>d;string s;ifstream f("input");for(int i=0;i<87;i++){f>>s;d[s]=i;}while(f>>s){Big m=0;for(char c:s)m=16*m+(c<='9'?c-'0':10+c-'a');masks.push_back(m);}
 M=masks.size();ALL=bit(M)-1;for(int z=0;z<87;z++)for(int i=0;i<M;i++)if(masks[i]&(Big(1)<<z))cover[z]|=bit(i);
 for(int i=0;i<4096;i++){s="000000";int j=i;for(int q=5;q>=0;q--){s[q]+=j%4;j/=4;}auto it=d.find(norm(s));sid[i]=it==d.end()?-1:it->second;}
 vector<set<int>>a(14);auto ed=[&](int i,int j){a[i].insert(j);a[j].insert(i);};for(int i=0;i<7;i++){ed(i,(i+1)%7);ed(i,i+7);ed(i+7,7+(i+2)%7);}for(int i=0;i<14;i++)copy(a[i].begin(),a[i].end(),nb[i]);
}
void prep(int S){n=0;fill(g,g+42,0);stars.clear();ports.clear();for(int i=0;i<14;i++){bool cut=S&bit(i);for(int j=0;j<3;j++)ix[i][j]=cut?n+j:n;n+=cut?3:1;}
 for(int i=0;i<14;i++){array<int,6> p;U st=0;for(int j=0;j<3;j++){int u=nb[i][j],h=find(nb[u],nb[u]+3,i)-nb[u];int v=ix[i][j],z=ix[u][h];g[v]|=bit(z);st|=bit(z);p[j*2]=v;p[2*j+1]=z;}if(S&bit(i))ports.push_back(p);else stars.push_back(st);}
 k=ports.size();U used=0;for(int i=0;i<n;i++){int v=-1,score=-1000;for(int j=0;j<n;j++)if(!(bit(j)&used)){int s=10*pop(used&g[j])+pop(g[j]);for(U a:stars)if(a&bit(j)){int z=pop(a&used);s+=z==2?35:z==1?7:0;}
 for(auto&p:ports)if(find(p.begin(),p.end(),j)!=p.end()){int z=0;for(int a:p)z+=!!(used&bit(a));s+=z==5?30:z*2;}if(s>score)score=s,v=j;}
 ord_[i]=v;rank_[v]=i;pre[v]=used&g[v];last[v].clear();incident[v].clear();for(U a:stars)if(a&bit(v)){U t=a&used;if(pop(t)==2){int j=ct(t);last[v].emplace_back(j,ct(t-bit(j)));}}used|=bit(v);}
 for(int h=0;h<k;h++){auto q=ports[h];sort(q.begin(),q.end(),[](int a,int b){return rank_[a]<rank_[b];});for(int v:q)incident[v].push_back(h);
 U*tab=prefix_[h];fill(tab,tab+5461,0);for(int z=0;z<4096;z++)if(sid[z]>=0&&cover[sid[z]]){int j=z;for(int l=5;l>=0;l--){col[ports[h][l]]=j%4;j/=4;}int p=0;tab[p]|=cover[sid[z]];for(int v:q){p=p*4+1+col[v];tab[p]|=cover[sid[z]];}}idx_[h]=0;}
}
bool solve(int i,int K){
 if(i==n){for(int h=0;h<k;h++){int z=0;for(int v:ports[h])z=4*z+col[v];leaf[h]=sid[z];if(!(cover[leaf[h]]&bit(wanted[h])))abort();}
 for(int v=0;v<n;v++){U t=g[v];while(t){if(col[v]==col[ct(t)])abort();t&=t-1;}}for(U st:stars){int colors=0;while(st){colors|=1<<col[ct(st)];st&=st-1;}if(__builtin_popcount(colors)!=2)abort();}return true;}
 int u=ord_[i],avail=(1<<min(4,K+1))-1;U p=pre[u];while(p){avail&=~(1<<col[ct(p)]);p&=p-1;}for(auto [v,z]:last[u]){int s=col[v],t=col[z];if(s==t)avail&=~(1<<s);else avail&=(1<<s)|(1<<t);}
 int score[4];for(int c=0;c<4;c++){score[c]=next_()&31;if(!(avail&(1<<c)))continue;for(int h:incident[u]){U q=prefix_[h][idx_[h]*4+1+c];if(!(q&bit(wanted[h])))avail&=~(1<<c);score[c]+=pop(q)*4;}}
 while(avail){int c=__builtin_ctz(avail);for(int a=c+1;a<4;a++)if((avail&(1<<a))&&score[a]>score[c])c=a;avail^=1<<c;col[u]=c;
 for(int h:incident[u])idx_[h]=4*idx_[h]+1+c;bool ok=solve(i+1,max(c+1,K));for(int h:incident[u])idx_[h]=(idx_[h]-1)/4;if(ok)return true;}return false;
}
vector<U> need;U box_[6];long long left_,area,queries;
void remove_(int p,int row){if(p==k-1){U t=need[row]&box_[p];left_-=pop(t);need[row]^=t;return;}U b=box_[p];while(b){int j=ct(b);b&=b-1;remove_(p+1,row*M+j);}}
void run(int S){prep(S);int rows=1;for(int i=1;i<k;i++)rows*=M;need.assign(rows,ALL);left_=(long long)rows*M;queries=0;int r=0;
 while(left_){while(!need[r])r++;int a=r;for(int i=k-2;i>=0;i--){wanted[i]=a%M;a/=M;}wanted[k-1]=ct(need[r]);queries++;
 if(!solve(0,0)){cout<<"REJECT "<<S;for(int i=0;i<k;i++)cout<<" "<<wanted[i];cout<<" after "<<queries<<endl;return;}
 for(int i=0;i<k;i++)box_[i]=cover[leaf[i]];remove_(0,0);}
 cout<<"PASS "<<S<<" "<<queries<<endl;
}
int main(){init();int S;while(cin>>S)run(S);}
'''
def orbit(S):
    return {sum(1<<((v//7)*7+(a*(v%7)+b)%7) for v in S) for a in (-1,1) for b in range(7)}
def reps(k):
    return [sum(1<<v for v in S) for S in itertools.combinations(range(14),k) if sum(1<<v for v in S)==min(orbit(S))]
with tempfile.TemporaryDirectory(dir=".") as d:
    w=Path(d);(w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=w,check=True)
    def run(masks,rs,timeout):
        (w/"input").write_text("\n".join(["".join(map(str,t)) for t in states]+[format(m,"x") for m in masks]))
        t0=time.monotonic()
        try:
            p=subprocess.run(["./run"],cwd=w,input="\n".join(map(str,rs)),text=True,capture_output=True,timeout=timeout,check=True)
            out=p.stdout
        except subprocess.TimeoutExpired as e:
            out=e.stdout or "";out=out.decode() if isinstance(out,bytes) else out
        passed=[];bad=[]
        for line in out.splitlines():
            t=line.split()
            if t[0]=="PASS":passed.append((int(t[1]),int(t[2])))
            if t[0]=="REJECT":bad.append((int(t[1]),[int(i) for i in t[2:t.index("after")]]))
        print("options",len(masks),"k",rs[0].bit_count(),"requested/completed/passed/rejected",len(rs),len(passed)+len(bad),len(passed),len(bad),
              "labelled passed",sum(len(orbit([i for i in range(14) if s>>i&1])) for s,q in passed),
              "witness boxes",sum(q for s,q in passed),"max boxes",max((q for s,q in passed),default=0),
              "time",round(time.monotonic()-t0,2),"first reject",bad[:1],flush=True)
        return {s for s,q in passed},bad
    # Passing at the smaller intersection cores suffices for all 55 actual
    # minimal masks. A failure at an intersection is only a request to refine.
    cores=[int(x,16) for x in "300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
    assert all(any(c&m==c for c in cores) for m in mins)
    t0=time.monotonic()
    for k in (4,5,6):
        rs=reps(k)
        covered,bad=run(cores,rs,max(10,min(42,220-(time.monotonic()-t0))))
        residual=[s for s in rs if s not in covered]
        if residual and k==4:
            run(mins,residual,105)
        if time.monotonic()-t0>200:break
```
