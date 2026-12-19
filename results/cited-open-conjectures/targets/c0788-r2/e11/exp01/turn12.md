```python
from pathlib import Path
import tempfile, subprocess

# Resolve the two specific residual height profiles from turn 11. Keep
# the actual joint assignments for pure-row residues and mixed-row total
# residues. Then use the triple and nine-direction inequalities exactly.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using I=long long;
using A=array<int,6>;
using V=array<int,5>;
using Key=array<unsigned char,6>;
using H=array<int,18>;
constexpr unsigned ALL=(1u<<18)-1;
constexpr int ds[]={2,3,6,9,18};
unsigned rot(unsigned m,int s){return ((m<<s)&ALL)|(m>>(18-s));}
int pc(unsigned m){return __builtin_popcount(m);}
V F[9][4][9],sub[9][4][9];
int opts[9],typ[6],p3[]={1,3,9,27,81,243,729};
A y,c;
struct Occ{A k;}; vector<Occ> occ;
struct Bucket{Key x;int total[2];}; // total fields are unused by the score
struct Group{Key x{};int a=0;map<Key,int> sub;};
map<Key,Group> groups[9][4];
int ker[18];
void tables(){
    for(auto &a:F)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(auto &a:sub)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(unsigned m=1;m<=ALL;++m){
        int n=pc(m);if(n<6 || n>7)continue;
        int s=0,z=__builtin_ctz(m);Key x{},q{};
        for(int t=0;t<18;++t)if(m>>t&1){
            if((t-z)%2)s|=1;if((t-z)%3)s|=2;
            ++x[t%3];++q[t%6];
        }
        auto &g=groups[n][s][x];g.x=x;
        int a=0,b=0;
        for(int t=0;t<6;++t){a+=t*q[t];b+=t*q[t];}
        g.a=s&2?a%3:z%3;
        g.sub[q]=s&1?b%2:z%2;
        opts[n]|=1<<s;
        unsigned d[9]={1};int p=0;
        for(int t=0;t<18;++t)if(m>>t&1)
            for(int k=++p;k>0;--k)d[k]|=rot(d[k-1],t);
        for(int k=0;k<=n;++k)for(int j=0;j<5;++j){
            unsigned w=0;
            for(unsigned v=d[k];v;v>>=ds[j])w|=v&((1u<<ds[j])-1);
            F[n][s][k][j]=min(F[n][s][k][j],pc(w)-1);
            if(!(s&2) && j<3){
                int w=0;
                for(int v=0;v<18;++v)if(d[k]>>v&1){
                    int q=(v+180-k*(z%3))%18;assert(q%3==0);
                    w|=1<<(q/3%ds[j]);
                }
                sub[n][s][k][j]=min(sub[n][s][k][j],pc(w)-1);
            }
        }
    }
    for(int z=0;z<18;++z)ker[z]=(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
}
vector<int> P,Q;
void filter(){
    P.clear();Q.clear();
    for(int p=0;p<64;++p)P.push_back(p);
    for(int q=0;q<729;++q)Q.push_back(q);
    for(auto &o:occ){
        V a{},b{};int mx=0,pr=0;A ep{},eq{};
        for(int i=0;i<6;++i){
            int k=o.k[i],s=typ[i];
            ep[i]=s&1?int(k==c[i]):k%2;
            eq[i]=s&2?int(k==c[i]):k%3;
            if(!k || k==c[i])continue;
            mx|=s;
            for(int j=0;j<5;++j)a[j]+=F[c[i]][s][k][j];
            if(!(s&2))for(int j=0;j<3;++j)b[j]+=sub[c[i]][s][k][j];
            else pr+=F[c[i]][s][k][1];
        }
        if(a[1]>=2 && a[3]>=8 && (!(mx&1) || (a[2]>=5 && a[4]>=17))){
            if(mx&1){P.clear();return;}
            P.erase(remove_if(P.begin(),P.end(),[&](int p){
                int z=0;for(int i=0;i<6;++i)z+=ep[i]*(p>>i&1);
                return !(z%2);
            }),P.end());
            if(P.empty())return;
        }
        bool fibre=b[0]>=1 && b[1]>=2 && b[2]>=5;
        bool only3=a[0]>=1 && a[2]>=5 && a[3]>=8 && a[4]>=17;
        if((fibre && pr>=2) || (only3 && a[1]>=2)){Q.clear();return;}
        if(!(mx&2) && (fibre || only3)){
            Q.erase(remove_if(Q.begin(),Q.end(),[&](int q){
                int z=0;for(int i=0;i<6;++i)z+=eq[i]*(q/p3[i]%3);
                return !(z%3);
            }),Q.end());
            if(Q.empty())return;
        }
    }
}
I score(const H &h){
    I d[19][18]{};d[0][0]=1;int n=0;
    for(int z=0;z<18;++z)for(int a=0;a<h[z];++a)
        for(int k=min(++n,18);k>0;--k){
            for(int t=z;t<18;++t)d[k][t]+=d[k-1][t-z];
            for(int t=0;t<z;++t)d[k][t]+=d[k-1][18+t-z];
        }
    I S=0;for(int t=0;t<18;++t)S+=ker[t]*d[18][t];return S;
}
map<H,I> memo;
I cached(H h){
    // Translation invariance; put a largest multiplicity first.
    int i=max_element(h.begin(),h.end())-h.begin();
    rotate(h.begin(),h.begin()+i,h.end());
    auto it=memo.find(h);if(it!=memo.end())return it->second;
    I v=score(h);if(memo.size()<200000)memo[h]=v;return v;
}
const Group* gg[6];Key qq[6];
I S,tr,st[10]{};
vector<int> seq;
struct Cell{int y,s,c;};
vector<Cell> cells;
bool flexible(){
    // Number of independent F3 increments, saturated at 2. Taking one
    // of two gives one increment; a partial triple gives two by itself.
    unsigned d[19][6][3]{};d[0][0][0]=1;int n=0;
    for(auto [y,s,c]:cells){
        for(int k=min(18,n+c);k>0;--k)for(int a=1;a<=min(k,c);++a){
            int inc=a<c?c-1:0;
            for(int r=0;r<6;++r)for(int j=0;j<=2;++j){
                unsigned v=d[k-a][r][j];if(v)
                    d[k][(r+a*s)%6][min(2,j+inc)]|=rot(v,a*y%18);
            }
        }
        n+=c;if(d[18][0][2]&1)return true;
    }
    return false;
}
void six(int i,const vector<int>&pp){
    if(i<6){
        int j=seq[i];
        for(auto &[x,a]:gg[j]->sub){
            vector<int> p;
            for(int t:pp)if((t>>j&1)==a)p.push_back(t);
            if(!p.empty()){qq[j]=x;six(i+1,p);}
        }return;
    }
    ++st[3];I block=tr;
    for(int p=0;p<2;++p)for(int u=0;u<3;++u){
        H h{};
        for(int j=0;j<6;++j)for(int s=0;s<6;++s)
            h[(10*(y[j]+3*u*s)+9*(s+p*y[j]))%18]+=qq[j][s];
        block+=cached(h);
    }
    if(block>0 || 3*tr>block)return;
    ++st[4];
    cells.clear();
    for(int j=0;j<6;++j)for(int s=0;s<6;++s)
        if(qq[j][s])cells.push_back({y[j],s,qq[j][s]});
    sort(cells.begin(),cells.end(),[](Cell a,Cell b){return a.c>b.c;});
    if(flexible()){++st[5];return;}
    if(++st[6]<=3){
        printf("nonflexible mod6 lift tr=%lld block=%lld counts per row:",tr,block);
        for(auto x:qq){printf(" ");for(int a:x)printf("%d",a);}puts("");
    }
}
void three(int i,const vector<int>&qu){
    if(i<6){
        int j=seq[i];
        for(auto &[x,g]:groups[c[j]][typ[j]]){
            vector<int> q;
            for(int t:qu)if(t/p3[j]%3==g.a)q.push_back(t);
            if(!q.empty()){gg[j]=&g;three(i+1,q);}
        }return;
    }
    ++st[1];tr=S;
    for(int u:{6,12}){
        H h{};
        for(int j=0;j<6;++j)for(int a=0;a<3;++a)
            h[(y[j]+u*a)%18]+=gg[j]->x[a];
        tr+=cached(h);
    }
    if(tr>0 || 3*S>tr)return;
    ++st[2];six(0,P);
}
void types(int i){
    if(i<6){
        for(int s=0;s<4;++s)if(opts[c[i]]>>s&1){typ[i]=s;types(i+1);}
        return;
    }
    filter();if(P.empty() || Q.empty())return;
    ++st[0];printf("type bits:");
    for(int s:typ)printf(" %d",s);
    printf("; parity assignments=%zu ternary assignments=%zu\n",P.size(),Q.size());
    fflush(stdout);
    seq={0,1,2,3,4,5};
    stable_sort(seq.begin(),seq.end(),[](int a,int b){
        return groups[c[a]][typ[a]].size()<groups[c[b]][typ[b]].size();
    });
    three(0,Q);
}
int main(){
    tables();
    for(int ex=0;ex<2;++ex){
        y=ex?A{0,1,6,7,12,13}:A{0,1,5,6,7,12};
        c=ex?A{6,6,6,6,6,7}:A{6,6,7,6,6,6};
        occ.clear();H h{};
        for(int i=0;i<6;++i)h[y[i]]=c[i];
        S=cached(h);fill(st,st+10,0);
        auto gen=[&](auto&&self,int i,int rem,int sum,A k)->void{
            if(i==6){if(!rem && sum%18==0)occ.push_back({k});return;}
            for(int a=0;a<=min(c[i],rem);++a){k[i]=a;self(self,i+1,rem-a,sum+a*y[i],k);}
        };
        gen(gen,0,18,0,{});
        printf("profile %d S=%lld cancelling occupancies=%zu\n",ex+1,S,occ.size());
        types(0);
        printf("types=%lld mod3=%lld pass triple=%lld mod6=%lld pass block=%lld "
               "flexible=%lld need joint F3 lift=%lld\n",st[0],st[1],st[2],st[3],st[4],st[5],st[6]);
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"nested"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
