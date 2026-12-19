```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using I3=array<int,3>; using I4=array<int,4>; using I6=array<int,6>;
int C2(int x){return x*(x-1)/2;}
int C3(int x){return x*(x-1)*(x-2)/6;}
int cube(int x){return x*x*x;}
struct Side {I3 x; int p,v;};
int main(){
    int j[6],k[6],col[6],edge[4][4]={},n=0;
    for(int u=0;u<4;u++)for(int w=u+1;w<4;w++){
        j[n]=u;k[n]=w;col[n]=(u^w)-1;edge[u][w]=edge[w][u]=n++;
    }
    vector<I6> perms;
    I4 pi={0,1,2,3};
    do{
        I6 m; for(int e=0;e<6;e++)m[e]=edge[pi[j[e]]][pi[k[e]]];
        perms.push_back(m);
    }while(next_permutation(pi.begin(),pi.end()));
    cout<<"a canonicalG (G,o) sideRecords labeledNegative nonsaturatedNegative invariantNegative"
          " joint maxVnegative maxVnonsaturatedNegative\n";
    for(int a=1;a<=12;a++){
        long long ng=0,no=0,ns=0,neg=0,interior=0,inv=0,joint=0;
        int mv=-1000000,mi=-1000000,printed=0;
        int radix=a/2+1, grids=1;
        for(int e=0;e<6;e++)grids*=radix;
        for(int code=0;code<grids;code++){
            I6 G; int t=code;
            for(int e=0;e<6;e++){G[e]=t%radix;t/=radix;}
            // S4 acts on the four outer directions, hence on their six edges.
            int stabilizer=0;
            for(auto &m:perms){
                int e=0;while(e<6 && G[e]==G[m[e]])e++;
                if(e==6)stabilizer++;
                else if(G[m[e]]<G[e]){stabilizer=0;break;}
            }
            if(!stabilizer)continue;
            int mult=24/stabilizer; ng++;
            I4 inc={},lo={},hi={a/4,a/4,a/4,a/4};
            I3 isum={},gmin={a,a,a};
            for(int e=0;e<6;e++){
                for(int v:{j[e],k[e]}){inc[v]+=G[e]; hi[v]=min(hi[v],G[e]/2);}
                isum[col[e]]+=G[e]; gmin[col[e]]=min(gmin[col[e]],G[e]);
            }
            int choices=1;
            for(int v=0;v<4;v++){
                lo[v]=max(0,(inc[v]-a+1)/2);
                choices*=max(0,hi[v]-lo[v]+1);
            }
            for(int oc=0;oc<choices;oc++){
                I4 o; int rem=oc,os=0;
                int pb=C3(a-1),vb=cube(a);
                for(int e=0;e<6;e++){pb-=2*C3(G[e]);vb-=2*cube(G[e]);}
                for(int v=0;v<4;v++){
                    int width=hi[v]-lo[v]+1;
                    o[v]=lo[v]+rem%width;rem/=width;os+=o[v];
                    int d=a+2*o[v]-inc[v];assert(d>=0);
                    pb+=4*((1-d)*C2(o[v])+2*C3(o[v]));
                    vb+=4*(2*cube(o[v])-3*d*o[v]*o[v]);
                }
                no++;
                I6 residual; I3 xmax={a,a,a};
                for(int e=0;e<6;e++){
                    residual[e]=G[e]-o[j[e]]-o[k[e]];
                    xmax[col[e]]=min(xmax[col[e]],residual[e]);
                }
                vector<vector<Side>> S(a+1);
                for(int h=0;h<=a;h++){
                    I3 l,u;
                    int ps[3][16]={},vs[3][16]={},sq[3][16]={};
                    for(int i=0;i<3;i++){
                        l[i]=max(0,(h+isum[i]-a+1)/2);
                        u[i]=min(xmax[i],h/2);
                        for(int x=l[i];x<=u[i];x++){
                            int d=a+2*x-h-isum[i];assert(d>=0);
                            ps[i][x]=2*((1-d)*C2(x)+2*C3(x));
                            vs[i][x]=2*(2*cube(x)-3*d*x*x);
                            for(int e=0;e<6;e++)if(col[e]==i){
                                int w=residual[e]-x;assert(w>=0);sq[i][x]+=w*w;
                            }
                        }
                    }
                    for(int x=l[0];x<=u[0];x++)for(int y=l[1];y<=u[1];y++)
                    for(int z=l[2];z<=u[2];z++){
                        int sum=x+y+z,q=a-os-sum,tu=h-sum;
                        if(q<0 || tu<0 || tu*tu+sq[0][x]+sq[1][y]+sq[2][z]>q*q)continue;
                        S[h].push_back({{x,y,z},-C3(h)+ps[0][x]+ps[1][y]+ps[2][z],
                                       -cube(h)+vs[0][x]+vs[1][y]+vs[2][z]});
                    }
                    ns+=S[h].size();
                    sort(S[h].begin(),S[h].end(),[](const Side &x,const Side &y){return x.p<y.p;});
                }
                // Ordered integral endpoint pairs include all half-integral midpoints.
                for(int h=0;h<=a;h++)for(int g=0;g+h<=a;g++){
                    if(S[h].empty()||S[g].empty())continue;
                    for(const Side &X:S[h]){
                        if(pb+X.p+S[g][0].p>=0)break;
                        for(const Side &Y:S[g]){
                            int p=pb+X.p+Y.p;if(p>=0)break;
                            bool pack=true;
                            for(int i=0;i<3;i++)if(X.x[i]+Y.x[i]>gmin[i])pack=false;
                            if(!pack)continue;
                            int v=vb+X.v+Y.v;
                            neg+=mult;mv=max(mv,v);
                            if(max(h,g)<a){interior+=mult;mi=max(mi,v);}
                            if(h==g && X.x==Y.x)inv+=mult;
                            if(v<=0)continue;
                            joint+=mult;
                            if(printed++<8){
                                cout<<"CANDIDATE a="<<a<<" G=";for(int u:G)cout<<u<<',';
                                cout<<" o=";for(int u:o)cout<<u<<',';
                                cout<<" h,x="<<h<<':';for(int u:X.x)cout<<u<<',';
                                cout<<" g,y="<<g<<':';for(int u:Y.x)cout<<u<<',';
                                cout<<" V="<<v<<" P="<<p<<endl;
                            }
                        }
                    }
                }
            }
        }
        cout<<a<<" "<<ng<<" "<<no<<" "<<ns<<" "<<neg<<" "<<interior<<" "<<inv<<" "
            <<joint<<" "<<(neg?to_string(mv):"-")<<" "<<(interior?to_string(mi):"-")<<endl;
    }
}
'''
with TemporaryDirectory() as td:
    root = Path(td)
    (root/"scan.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(root/"scan.cpp"),"-o",str(root/"scan")],check=True)
    subprocess.run([str(root/"scan")],check=True)
```
