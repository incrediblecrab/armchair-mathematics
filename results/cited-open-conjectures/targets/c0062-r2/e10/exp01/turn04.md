```python
import base64,zlib
exec(zlib.decompress(base64.b64decode("""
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
""")))
cert=r'''
#include <chrono>
auto start=chrono::steady_clock::now();
I total=0,noM=0,finiteK=0,bands=0,gaps=0,badfinite=0,badband=0,badgap=0,failed=0;
int maxB=0,maxK=0; Z peak=0;
void stats(int i,int j){
    printf("through %d,%d pairs=%ld m0=%ld finite=%ld bands=%ld gaps=%ld badFinite=%ld badBand=%ld badGap=%ld failedPairs=%ld maxB=%d maxSampleK=%d peak=%s\n",
      i,j,long(total),long(noM),long(finiteK),long(bands),long(gaps),long(badfinite),long(badband),long(badgap),long(failed),maxB,maxK,dec(peak).c_str());fflush(stdout);
}
void paircheck(int i,int j,int f,int m,const V &r){
    if(f!=1)return;
    ++total;
    if(m==0){++noM;for(auto c:r.c)assert(c>=0);return;}
    bool fail=false;
    int a0=0,a1=r.Q-1,T=r.T,B=T-1,D=m-1;
    auto emptyrow=[&](int a){return all_of(&r.c[a*T],r.c.data()+(a+1)*T,[](I c){return !c;});};
    while(a0<=a1&&emptyrow(a0))++a0;while(a1>=a0&&emptyrow(a1))--a1;
    assert(a1>=a0);
    int W=a1-a0+1;
    maxB=max(maxB,B);
    vector<vector<Z>> band(m,vector<Z>(W*T));
    vector<Z> gap((W-1)*m*m);
    const int K=max(m,B+3+D);maxK=max(maxK,K);
    for(int k=1;k<=K;k++){
        vector<Z>x((W-1)*k+T);
        for(int a=0;a<W;a++)for(int b=0;b<T;b++)x[a*k+b]+=r.c[(a+a0)*T+b];
        for(int s=0;s<m;s++){
            Z sum=0;for(auto &c:x)c=(sum+=c);
            assert(!x.empty()&&x.back()==0);x.pop_back();
        }
        if(k<=B+2){
            ++finiteK;
            auto mm=minmax_element(x.begin(),x.end());peak=max(peak,*mm.second);
            if(*mm.first<0){
                if(!badfinite)printf("actual neg row,col,k,d,c: %d %d %d %ld %s\n",i,j,k,long(k*a0+(mm.first-x.begin())),dec(*mm.first).c_str());
                ++badfinite;fail=true;
            }
        }
        x.resize((W-1)*k+T);
        int h=k-(B+3);
        if(h>=0&&h<=D)
            for(int a=0;a<W;a++)copy_n(&x[a*k],T,&band[h][a*T]);
        int w=k-(B+1);
        if(w>=0&&w<=D)for(int a=0;a<W-1;a++)for(int u=0;u<=w;u++)
            gap[(a*m+u)*m+w-u]=x[a*k+B+u];
    }
    bands+=W*T;gaps+=W-1;
    for(int ord=0;ord<=D;ord++){
        if(any_of(band[0].begin(),band[0].end(),[](Z x){return x<0;})){
            if(!badband)printf("negative band difference row,col,order: %d %d %d\n",i,j,ord);
            badband++;fail=true;
        }
        for(int h=0;h<D-ord;h++)for(int s=0;s<W*T;s++)band[h][s]=band[h+1][s]-band[h][s];
    }
    for(int a=0;a<W-1;a++){
        Z *g=&gap[a*m*m];
        for(int v=0;v<=D;v++)for(int l=1;l<=D-v;l++)for(int u=D-v;u>=l;u--)
            g[u*m+v]-=g[(u-1)*m+v];
        for(int u=0;u<=D;u++)for(int l=1;l<=D-u;l++)for(int v=D-u;v>=l;v--)
            g[u*m+v]-=g[u*m+v-1];
        for(int u=0;u<=D;u++)for(int v=0;v<=D-u;v++)if(g[u*m+v]<0){
            if(!badgap)printf("negative mixed difference row,col,i,p,h: %d %d %d %d %d\n",i,j,a+a0,u,v);
            ++badgap;fail=true;
        }
    }
    failed+=fail;
    if(total%2000==0)stats(i,j);
    if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>242){
        stats(i,j);puts("time guard: partial");exit(0);
    }
}
void endcheck(){stats(230,230);puts("sweep complete");}
'''
print("CERT_PLUGIN",base64.b64encode(zlib.compress(cert.encode(),9)).decode(),flush=True)
run(cert)
```
