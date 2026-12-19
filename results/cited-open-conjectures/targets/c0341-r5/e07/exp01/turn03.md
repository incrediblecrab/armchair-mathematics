```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Self-contained: regenerate the maps because files did not persist across runs.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<unsigned char,24>; using U=uint64_t;
int rot(int d,int s=1){return d-d%3+(d%3+s)%3;}
vector<vector<int>> faces(const string&o){
    vector<vector<int>> fs; bool used[48]={};
    for(int i=0;i<int(o.size());i++)if(!used[i]){
        fs.emplace_back();int d=i;
        do{used[d]=1;fs.back().push_back(d);d=rot(o[d]);}while(d!=i);
    }return fs;
}
string canon(const string&o){
    int n=o.size(),sz[48],key[48],mx=-1;
    for(auto&f:faces(o))for(int d:f)sz[d]=f.size();
    for(int i=0;i<n;i++){int a=sz[i],b=sz[int(o[i])];
        mx=max(mx,key[i]=64*max(a,b)+min(a,b));}
    string best(n,100);
    for(int r=0;r<n;r++)if(key[r]==mx)for(int s:{1,2}){
        int id[48],order[48],used=0,cmp=0;fill(id,id+n,-1);
        auto add=[&](int d){for(int k=0;k<3;k++,d=rot(d,s)){
            id[d]=used;order[used++]=d;}};
        add(r);string z(n,0);
        for(int i=0;i<n;i++){int b=o[order[i]];if(id[b]<0)add(b);z[i]=id[b];
            if(!cmp && z[i]!=best[i])cmp=z[i]<best[i]?-1:1;
            if(cmp>0)break;}
        if(cmp<0)best=z;
    }return best;
}
vector<string> catalog(){
    string ini;for(int x:{3,5,4,0,2,1})ini+=char(x);
    vector<string> cur{canon(ini)};
    for(int f=3;f<10;f++){
        unordered_set<string> nxt;
        for(auto&o:cur)for(auto&side:faces(o))for(int i=0;i<int(side.size());i++)
            for(int j=i;j<int(side.size());j++){
                int a=side[i],b=side[j],x=o.size(),y=x+3,A=o[a],B=o[b];
                string z=o;z.resize(y+3);
                auto link=[&](int u,int v){z[u]=v;z[v]=u;};
                link(x+1,y+1);
                if(a==b){link(a,x);link(x+2,y);link(y+2,A);}
                else{link(a,x);link(x+2,A);link(b,y);link(y+2,B);}
                nxt.insert(canon(z));
            }
        cur.assign(nxt.begin(),nxt.end());
    }sort(cur.begin(),cur.end());return cur;
}
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
bool ok(int l,int c){return l%2?c<=l/2:3-c<=l/2;}
const U ALL=(1ull<<35)-1;
int triples[35];U tab[6][5][128],reps=0;
void tables(){
    int n=0;bool got[4]={};
    for(int x=0;x<128;x++)if(pc(x)==3){
        triples[n]=x;int c=pc(x&7);if(!got[c])reps|=1ull<<n,got[c]=1;n++;
    }
    for(int l=0;l<6;l++)for(int k=0;k<5;k++)for(int m=1;m<128;m++){
        int a=7*k+idx(m);U z=tab[l][k][m&(m-1)];
        for(int b=0;b<35;b++)if(ok(l,pc(triples[a]&triples[b])))z|=1ull<<b;
        tab[l][k][m]=z;
    }
}
U image(int l,U d){
    return tab[l][0][d&127]|tab[l][1][(d>>7)&127]|tab[l][2][(d>>14)&127]|
        tab[l][3][(d>>21)&127]|tab[l][4][d>>28];
}
struct Core{
    int u[24],v[24],a[24],b[24],deg[10]{},adj[10]{},r[10],ord[10],pos[10];
    vector<int> out[10]; bool simple=true,skip=false;
    vector<pair<unsigned,int>> tests;vector<Row> rows;Row x;
    Core(const string&o){
        int f[48],n=0;
        for(auto&side:faces(o)){for(int d:side)f[d]=n;n++;}
        int e=0;
        for(int d=0;d<48;d++)if(d<o[d]){
            u[e]=d/3;v[e]=o[d]/3;int p=a[e]=f[d],q=b[e]=f[int(o[d])];
            if(p==q)abort();
            if(adj[p]&(1<<q))simple=false;
            deg[p]++;deg[q]++;adj[p]|=1<<q;adj[q]|=1<<p;e++;
        }
        // In a triple containing all neighbors of p, edges incident to p
        // already have internal weight 9. No other internal edge can be positive.
        for(int p=0;p<10;p++){
            if(deg[p]>9)skip=true;
            if(pc(adj[p])==2){int q=idx(adj[p]);if(adj[p]&adj[q])skip=true;}
        }
        if(skip)return;
        int seen=0;
        for(int j=0;j<10;j++){
            int best=-1,score=100000;
            for(int p=0;p<10;p++)if(!(seen>>p&1)){
                int k=0;for(int e=0;e<24;e++)
                    if((a[e]==p && !(seen>>b[e]&1))||(b[e]==p && !(seen>>a[e]&1)))k++;
                int key=100*k-deg[p];if(key<score)score=key,best=p;
            }seen|=1<<best;ord[j]=best;pos[best]=j;
        }
        for(int e=0;e<24;e++){
            if(pos[a[e]]>pos[b[e]])swap(a[e],b[e]);out[pos[a[e]]].push_back(e);
        }
        auto cover=[&](int s,int k){
            for(int t=s;t;t=(t-1)&s)if(pc(t)==k){
                bool yes=true;int rem=s^t;
                for(int m=rem;m;m&=m-1)if(adj[idx(m)]&rem){yes=false;break;}
                if(yes)return true;
            }return false;
        };
        for(int s=0;s<1024;s++){
            int k=pc(s);if(k!=3 && (k!=5 || !(s&1)))continue;
            if(cover(s,k/2)||(k==5 && cover(1023^s,2)))continue;
            unsigned mask=0;for(int e=0;e<24;e++)
                if((s>>a[e]&1)&&(s>>b[e]&1))mask|=1u<<e;
            tests.emplace_back(mask,k==3?9:18);
        }
        for(int p=0;p<10;p++)r[p]=9-deg[p];
        gen(0,0,r[ord[0]]);
    }
    void gen(int j,int h,int left){
        if(j==10){
            for(auto [mask,bound]:tests){
                int sum=0;for(;mask;mask&=mask-1)sum+=x[idx(mask)];
                if(sum>bound)return;
            }rows.push_back(x);return;
        }
        if(h==int(out[j].size())){
            if(!left)gen(j+1,0,j==9?0:r[ord[j+1]]);
            return;
        }
        int e=out[j][h],p=b[e],hi=min(left,r[p]),lo=h+1==int(out[j].size())?left:0;
        for(int k=lo;k<=hi;k++){
            r[p]-=k;x[e]=k+1;gen(j,h+1,left-k);r[p]+=k;
        }
    }
    int nb[16][3],ln[16][3],nn[16];array<int,16> sol;
    bool solve(array<U,16>d,unsigned q){
        while(q){int p=idx(q);q&=q-1;
            for(int j=0;j<nn[p];j++){int t=nb[p][j];U z=d[t]&image(ln[p][j],d[p]);
                if(!z)return false;if(z!=d[t]){d[t]=z;q|=1u<<t;}}
        }
        int p=-1,score=1000;
        for(int i=0;i<16;i++){int n=pc(d[i]);if(n>1&&4*n-nn[i]<score)p=i,score=4*n-nn[i];}
        if(p<0){for(int i=0;i<16;i++)sol[i]=triples[idx(d[i])];return true;}
        for(U m=d[p];m;m&=m-1){d[p]=m&-m;if(solve(d,1u<<p))return true;}
        return false;
    }
    bool color(const Row& l){
        fill(nn,nn+16,0);int pivot=0;
        for(int e=0;e<24;e++){
            if(l[e]<l[pivot])pivot=e;
            if(l[e]>=6)continue;
            int p=u[e],q=v[e];nb[p][nn[p]]=q;ln[p][nn[p]++]=l[e];
            nb[q][nn[q]]=p;ln[q][nn[q]++]=l[e];
        }
        array<U,16>d;d.fill(ALL);d[u[pivot]]=1;d[v[pivot]]=reps;
        return solve(d,(1u<<u[pivot])|(1u<<v[pivot]));
    }
    pair<int,int> run(int id){
        int n=rows.size(),nw=(n+63)/64,bank=0,fail=0;
        vector<U> allow(24*4*nw),left(nw,~0ull);
        if(n%64)left.back()=(1ull<<(n%64))-1;
        for(int i=0;i<n;i++)for(int e=0;e<24;e++)for(int c=0;c<=3;c++)
            if(ok(rows[i][e],c))allow[(4*e+c)*nw+(i>>6)]|=1ull<<(i%64);
        for(int w=0;w<nw;w++)while(left[w]){
            int i=64*w+idx(left[w]);
            if(!color(rows[i])){
                if(!fail){cout<<"TRIPLE_FAIL core "<<id<<" lengths";
                    for(int t:rows[i])cout<<" "<<t;cout<<endl;}
                fail++;left[w]&=left[w]-1;continue;
            }
            int off[24];for(int e=0;e<24;e++){
                int c=pc(sol[u[e]]&sol[v[e]]);if(!ok(rows[i][e],c))abort();
                off[e]=(4*e+c)*nw;
            }
            for(int t=w;t<nw;t++){U m=left[t];
                for(int e=0;m && e<24;e++)m&=allow[off[e]+t];
                left[t]&=~m;
            }
            if(left[w]&(1ull<<(i%64)))abort();bank++;
        }return {bank,fail};
    }
};
int main(){
    auto start=chrono::steady_clock::now();auto cat=catalog();tables();
    if(cat.size()!=14468)abort();
    long long sums[2][5]={};int upto=0,largest=0,at=-1;
    for(int id=0;id<int(cat.size());id++){
        Core c(cat[id]);auto& t=sums[c.simple];t[0]++;
        if(!c.rows.empty()){
            t[1]++;t[2]+=c.rows.size();
            if(int(c.rows.size())>largest)largest=c.rows.size(),at=id;
            auto [b,f]=c.run(id);t[3]+=b;t[4]+=f;
        }upto++;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
    }
    cout<<"completed catalog prefix "<<upto<<"/"<<cat.size()<<" largest admissible count "
        <<largest<<" at "<<at<<endl;
    for(int j:{0,1}){cout<<"simple_dual="<<j<<" cores, nonempty, admissible positive rows, certificates, failures:";
        for(auto n:sums[j])cout<<" "<<n;cout<<endl;}
}
'''
with TemporaryDirectory(prefix="positive9_",dir=".") as d:
    p=Path(d).resolve()
    (p/"test.cpp").write_text(src)
    q=subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","test.cpp","-o","test"],
                     cwd=p,capture_output=True,text=True)
    assert q.returncode==0,q.stderr
    subprocess.run([str(p/"test")],cwd=p,timeout=275,check=True)
```
