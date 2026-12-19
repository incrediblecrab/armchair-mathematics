```python
import itertools, subprocess, tempfile
from pathlib import Path
from collections import Counter

def canon(t):
    m=dict(zip(dict.fromkeys(t),range(len(t))))
    return tuple(m[x] for x in t)
D=list(itertools.permutations(range(4),2)); di={v:i for i,v in enumerate(D)}
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
opts=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800080800000 20050010210c30 1400c005000000382".split()]
def wcanon(w):
    t=canon(tuple(c for j in w for c in D[j]))
    return tuple(di[t[i:i+2]] for i in range(0,len(t),2))
words={}; lut=[]
for w in itertools.product(range(12),repeat=5):
    q=wcanon(w)
    lut.append(words.setdefault(q,len(words)))
assert len(words)==10376
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint16_t;using L=uint64_t;using Mat=array<U,12>;using V=vector<int>;
using Cl=array<int,4>;constexpr int N=32768,K=512;
int W,NW,rev_[12],lookup_[248832],priority_[10400],inverse_[10400];Mat T[12][8];
using F=array<L,K>;vector<F> cols,deny_;vector<vector<L>> rows,J;
vector<array<int,3>> centre[8];vector<pair<int,int>> arms[8][12];vector<array<int,5>> words;
Mat mul(const Mat&a,const Mat&b){Mat r{};for(int i=0;i<12;i++){int t=a[i];while(t){r[i]|=b[__builtin_ctz(t)];t&=t-1;}}return r;}
Mat transpose(const Mat&a){Mat b{};for(int i=0;i<12;i++){int t=a[i];while(t){b[__builtin_ctz(t)]|=1<<i;t&=t-1;}}return b;}
bool hit(const Mat&a,const Mat&bt){for(int i=0;i<12;i++)if(a[i]&bt[i])return true;return false;}
using P2=array<Mat,64>;using P3=array<Mat,512>;map<array<int,2>,P2> two_;map<array<int,3>,P3> three_;
const P2&two(int a,int b){auto [it,f]=two_.try_emplace({a,b});if(f)for(int i=0;i<8;i++)for(int j=0;j<8;j++)it->second[8*i+j]=mul(T[a][i],T[b][j]);return it->second;}
const P3&three(int a,int b,int c){auto [it,f]=three_.try_emplace({a,b,c});if(f){auto&x=two(a,b);for(int i=0;i<64;i++)for(int j=0;j<8;j++)it->second[8*i+j]=transpose(mul(x[i],T[c][j]));}return it->second;}
int size_(const F&a){int s=0;for(L x:a)s+=__builtin_popcountll(x);return s;}
int word(int a,int b,int c,int d,int e){return lookup_[(((a*12+b)*12+c)*12+d)*12+e];}
void init(){ifstream f("tables");for(auto&j:rev_)f>>j;for(int m=0;m<8;m++)for(int i=0;i<12;i++)for(int j=0;j<12;j++)for(int k=0;k<12;k++){int t;f>>t;if(t){T[k][m][rev_[i]]|=1<<j;arms[m][rev_[i]].emplace_back(rev_[j],rev_[k]);if(t==2)centre[m].push_back({i,j,k});}}
 ifstream wf("words");array<int,5>w;while(wf>>w[0]){for(int j=1;j<5;j++)wf>>w[j];words.push_back(w);}W=words.size();NW=(W+63)/64;ifstream lf("lookup",ios::binary);lf.read((char*)lookup_,sizeof(lookup_));if(!lf)abort();
 rows.assign(N,vector<L>(NW));cols.resize(W);deny_.resize(W);J.assign(W,vector<L>(NW));
 for(int h=0;h<W;h++){auto w=words[h];auto&a=two(w[0],w[1]);auto&b=three(w[2],w[3],w[4]);int n=0;for(auto&x:a)for(auto&y:b){if(hit(x,y)){rows[n][h/64]|=1ULL<<(h%64);cols[h][n/64]|=1ULL<<(n%64);}n++;}}
 V order(W);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[](int a,int b){return size_(cols[a])>size_(cols[b]);});for(int i=0;i<W;i++)priority_[order[i]]=i,inverse_[i]=order[i];
 map<int,int> histogram;int best=N,countbest=0;
 for(int u=0;u<12;u++)for(int v=0;v<12;v++)for(int z=0;z<12;z++){F all{};for(int x=0;x<12;x++)for(int y=0;y<12;y++){auto&c=cols[word(u,v,x,z,y)];for(int i=0;i<K;i++)all[i]|=c[i];}int missing=N-size_(all);histogram[missing]++;if(missing<best)best=missing,countbest=0;if(best==missing)countbest++;}
 cout<<"three fixed spokes, minimum excluded pentagon patterns "<<best<<" attained by "<<countbest<<" of 1728 labelled triples; max excluded "<<histogram.rbegin()->first<<endl;
}
void project(const Cl&m){
 for(auto&v:J)fill(v.begin(),v.end(),0);
 for(auto c:centre[m[0]])for(auto [a0,b0]:arms[m[1]][c[0]])for(auto [a1,b3]:arms[m[2]][c[1]])for(auto [a3,b1]:arms[m[3]][c[2]]){
 for(int x=0;x<12;x++)for(int y=0;y<12;y++){int i=word(a0,a1,x,a3,y),j=priority_[word(b0,b1,rev_[x],b3,rev_[y])];J[i][j/64]|=1ULL<<(j%64);}}
}
long long run(Cl m){project(m);V num(W),order(W);int universal=0;long long np=0;
 for(int h=0;h<W;h++){auto&d=deny_[h];d.fill(~0ULL);int active[K];iota(active,active+K,0);int n=K;
 for(int i=0;i<NW;i++){L b=J[h][i];np+=__builtin_popcountll(b);while(b&&n){int s=64*i+__builtin_ctzll(b);b&=b-1;auto&accept=cols[inverse_[s]];int t=0;for(int j=0;j<n;j++){int k=active[j];if((d[k]&=~accept[k]))active[t++]=k;}n=t;}}
 num[h]=size_(d);universal+=!num[h];order[h]=h;}
 sort(order.begin(),order.end(),[&](int a,int b){return num[a]<num[b];});
 long long bad=0;int firstA=-1,firstB=-1;
 for(int r=0;r<N;r++){F left;left.fill(~0ULL);int active[K],n=K;iota(active,active+K,0);auto&v=rows[r];
 for(int h:order){if(num[h]==N)break;if(!(v[h/64]&(1ULL<<(h%64))))continue;if(!num[h]){n=0;break;}auto&d=deny_[h];int t=0;
 for(int j=0;j<n;j++){int k=active[j];if((left[k]&=d[k]))active[t++]=k;}n=t;if(!n)break;}
 for(int j=0;j<n;j++){int k=active[j];bad+=__builtin_popcountll(left[k]);if(firstA<0){firstA=r;firstB=64*k+__builtin_ctzll(left[k]);}}}
 cout<<"claw ";for(int x:m)cout<<x;cout<<" cut pairs "<<np<<" universal responses "<<universal<<" uncovered "<<bad<<" first "<<firstA<<" "<<firstB<<endl;return bad;
}
int main(){init();Cl m;while(cin>>m[0]){for(int j=1;j<4;j++)cin>>m[j];run(m);}}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    from array import array
    p=Path(d);(p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=p,check=True)
    (p/"lookup").write_bytes(array("i",lut).tobytes())
    (p/"words").write_text("\n".join(" ".join(map(str,w)) for w in words))
    with (p/"tables").open("w") as f:
        print(*(di[d[::-1]] for d in D),file=f)
        for m in opts:
            for a,b,c in itertools.product(D,repeat=3):
                t=a+b+c;s=canon(t)
                print((1+int(t==s)) if m>>ids[s]&1 else 0,end=" ",file=f)
            print(file=f)
    # From the all-bare claw, increase the number of substituted claw vertices.
    configs=sorted(itertools.product(range(8),repeat=4),
                   key=lambda v:(sum(x!=0 for x in v),sum(x>1 for x in v),v))
    import time
    t=time.monotonic()
    try:
        run=subprocess.run(["./run"],cwd=p,input="\n".join(" ".join(map(str,v)) for v in configs),capture_output=True,text=True,timeout=248,check=True)
        out=run.stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout.decode() if isinstance(e.stdout,bytes) else e.stdout
    lines=[x for x in out.splitlines() if x.startswith("claw ")]
    print(out.splitlines()[0])
    records=[(line.split()[1],int(line.split("uncovered ")[1].split()[0])) for line in lines]
    print("first cases",*lines[:5],sep="\n")
    print("last",lines[-1] if lines else None)
    print("complete claw choices",len(records),"each with",32768**2,"pentagon-pair choices",
          "by (# nonbare, #uncovered pairs)",sorted(Counter((sum(c!="0" for c in v),b) for v,b in records).items())[:100],
          "seconds",round(time.monotonic()-t,1))
    print("first nontrivial failures",*[line for line,(v,b) in zip(lines,records) if b>(v=="0000")][:12],sep="\n")
```
