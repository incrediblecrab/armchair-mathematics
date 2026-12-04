```python
import os, subprocess, tempfile

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z=__int128_t;
using ll=int64_t;
using K=array<int,4>;
using S=array<int,3>;
ll bin[25][25], nt[5][2][5][5];
ll ch(int n,int k){return k>=0 && k<=n ? bin[n][k]:0;}
Z add(Z x,Z y){Z z;if(__builtin_add_overflow(x,y,&z))abort();return z;}
Z mul(Z x,Z y){Z z;if(__builtin_mul_overflow(x,y,&z))abort();return z;}
struct U{int id;ll w;};
struct G{S s;vector<pair<int,ll>> terms;};
struct Pair{int side,x,y,k,sign;};
struct Stats{ll slots=0,both=0,fib=0,mix=0,pos=0,neg=0;};
void test(int mode,int d,int X,int Y,int fixed,Stats &st){
    ++st.slots;
    // 3: X=m. 4: (X,Y)=(B,F). 5: (X,Y)=(B,C).
    map<S,map<K,ll>> raw[3];
    for(int p=0;p<=6;p++)for(int q=0;q<=6-p;q++)for(int r=0;r<=6-p-q;r++){
        int f=6-p-q-r,l=p+r;
        ll w0=mode==3?ch(X,p):ch(X,q)*(mode==4?ch(Y,f):ch(Y,r));
        if(!w0)continue;
        for(int j=0;j<=q+r;j++)for(int v=0;v<=f;v++){
            int J=j+v;
            ll w1=w0*ch(q+r,j)*ch(f,v);
            int ns=mode==3?p+J-X-d:6-d-X-Y-p-J;
            if(mode!=4 && ns<0)continue;
            for(int t=0;t<=l;t++){
                int as=6-X-Y-d-t;
                if(mode==4 && as<0)continue;
                for(int o=-1;o<=1;o++){
                    ll w=w1*ch(l,t);
                    if(mode==3)w*=ch(J-d,fixed+o+p+J);
                    if(mode==4)w*=ch(l-t-d,fixed+o+l);
                    if(mode==5)w*=ch(f-v-d,fixed+o);
                    if(!w)continue;
                    if(mode==3){
                        for(int b=0;b<=l-t;b++)for(int g=0;g<=f-v;g++)
                            raw[o+1][{t,o+t+b,o-g}][{q,r,f,ns}]+=w*ch(l-t,b)*ch(f-v,g);
                    }else if(mode==4){
                        for(int e=0;e<=J;e++)for(int g=0;g<=f-v;g++)
                            raw[o+1][{-p-J,o+p+e,o-g}][{p,r,as,0}]+=w*ch(J,e)*ch(f-v,g);
                    }else{
                        for(int e=0;e<=J;e++)for(int b=0;b<=l-t;b++)
                            raw[o+1][{t,o+p+e,o+t+b}][{p,f,ns,0}]+=w*ch(J,e)*ch(l-t,b);
                    }
                }
            }
        }
    }
    if(raw[0].empty()||raw[2].empty())return;
    ++st.both;
    map<K,int> kid;
    vector<K> keys;
    vector<G> groups[3];
    for(int side=0;side<3;side++)for(auto &entry:raw[side]){
        G g{entry.first,{}};
        for(auto &[key,w]:entry.second){
            auto [it,ins]=kid.emplace(key,keys.size());
            if(ins)keys.push_back(key);
            g.terms.emplace_back(it->second,w);
        }
        groups[side].push_back(move(g));
    }
    int dim[4]={1,1,1,1};
    for(K k:keys)for(int a=0;a<4;a++)dim[a]=max(dim[a],2*k[a]+1);
    int N=dim[0]*dim[1]*dim[2]*dim[3],H=keys.size();
    vector<vector<U>> uc(H*H);
    for(int a=0;a<H;a++)for(int b=0;b<=a;b++){
        vector<U> z{{0,1}};
        for(int t=0;t<4;t++){
            vector<U> zz;
            int x=keys[a][t],y=keys[b][t];
            for(auto vv:z)for(int u=max(x,y);u<=x+y;u++)
                zz.push_back({vv.id*dim[t]+u,vv.w*ch(u,x)*ch(x,x+y-u)});
            z.swap(zz);
        }
        uc[a*H+b]=move(z);
    }
    map<S,vector<Pair>> sums;
    for(int side=0;side<2;side++){
        auto &left=groups[1-side],&right=groups[1+side];
        for(int x=0;x<(int)left.size();x++)for(int y=(side?0:x);y<(int)right.size();y++){
            S s;int k=0;
            for(int t=0;t<3;t++){
                s[t]=left[x].s[t]+right[y].s[t];
                int z=abs(left[x].s[t]-right[y].s[t])/2;
                assert(z<=4);k=5*k+z;
            }
            sums[s].push_back({side,x,y,k,side?-1:(x==y?1:2)});
        }
    }
    vector<array<Z,125>> acc(N);
    vector<bool> seen(N,false);
    for(auto &[sum,pairs]:sums){
        vector<int> used;
        for(auto [side,x,y,k,sign]:pairs){
            for(auto [a,w]:groups[1-side][x].terms)for(auto [b,v]:groups[1+side][y].terms){
                ll scale=sign*w*v;
                for(auto [u,h]:uc[max(a,b)*H+min(a,b)]){
                    if(!seen[u]){used.push_back(u);seen[u]=true;}
                    acc[u][k]=add(acc[u][k],Z(scale)*h);
                }
            }
        }
        int pi[3]={abs(sum[0])%2,abs(sum[1])%2,abs(sum[2])%2};
        for(int u:used){
            auto &w=acc[u];int J[3]={-1,-1,-1};bool neg=false;
            for(int a=0;a<125;a++)if(w[a]){
                J[0]=max(J[0],a/25);J[1]=max(J[1],a/5%5);J[2]=max(J[2],a%5);
                neg|=w[a]<0;
            }
            if(J[0]>=0){
                st.fib++;st.mix+=neg;
                // Tensor product of the three exact finite-difference transforms.
                for(int t=0,step=25;t<3;t++,step/=5){
                    for(int a=0;a<=J[0];a++)for(int b=0;b<=J[1];b++)for(int c=0;c<=J[2];c++){
                        int j=t==0?a:t==1?b:c;
                        if(j)continue;
                        int base=25*a+5*b+c;Z out[5]{};
                        for(int h=0;h<=J[t];h++)for(int k=0;k<=J[t];k++)
                            out[h]=add(out[h],mul(w[base+step*k],nt[J[t]][pi[t]][k][h]));
                        for(int h=0;h<=J[t];h++)w[base+step*h]=out[h];
                    }
                }
                for(int k=0;k<125;k++){
                    st.pos+=w[k]>0;
                    if(w[k]<0 && ++st.neg==1)
                        cout<<"basis obstruction, NOT a violation: mode,d,X,Y,fixed,sum,union_id,k = "
                            <<mode<<" "<<d<<" "<<X<<" "<<Y<<" "<<fixed<<" "
                            <<sum[0]<<","<<sum[1]<<","<<sum[2]<<" "<<u<<" "<<k<<endl;
                }
            }
            w={};seen[u]=false;
        }
    }
}
int main(int argc,char **argv){
    for(int n=0;n<25;n++){bin[n][0]=bin[n][n]=1;for(int k=1;k<n;k++)bin[n][k]=bin[n-1][k-1]+bin[n-1][k];}
    for(int J=0;J<5;J++)for(int p=0;p<2;p++)for(int k=0;k<=J;k++){
        ll a[5]{};for(int v=0;v<=J;v++){
            a[v]=1;for(int h=0;h<k;h++)a[v]*=v-h;
            for(int h=k;h<J;h++)a[v]*=v+p+1+h;
        }
        for(int t=0;t<=J;t++){nt[J][p][k][t]=a[0];for(int h=0;h<J-t;h++)a[h]=a[h+1]-a[h];}
    }
    auto start=chrono::steady_clock::now();
    for(int arg=1;arg<argc;arg++){
        int mode=atoi(argv[arg]);
        for(int d=4;d>=1;d--){
            Stats st;
            for(int X=0;X<=6-d;X++)for(int Y=0;Y<=(mode==3?0:6-d-X);Y++)
                for(int h=1;h<=5-d;h++)
                    test(mode,d,X,Y,mode==5?h:h-6,st);
            cout<<"profile "<<mode<<" d="<<d<<" slots/both/fibers/mixed/positive/negative: "
                <<st.slots<<" "<<st.both<<" "<<st.fib<<" "<<st.mix<<" "<<st.pos<<" "<<st.neg
                <<" elapsed_s="<<chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-start).count()<<endl;
        }
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "single")
    subprocess.run(["g++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
                   input=source, text=True, check=True)
    try:
        subprocess.run([exe, "5", "4", "3"], timeout=265, check=True)
    except subprocess.TimeoutExpired:
        print("Time slice ended; only completed deficit lines count.")
```
