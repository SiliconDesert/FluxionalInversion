def B(x):
    y=9*x-1;k=0
    while y%2==0:y//=2;k+=1
    m=y+1;l=0
    while m%2==0:m//=2;l+=1
    return m,k,l
def coarse(d): return 116 if d==2 else 62 if d==3 else 35
fails_ref=[];fails_c=[];late_r=[];late_c=[];first1=[]
for x0 in range(3,400000,2):
    x=x0;Pr=Pc=1;D=0;fr=fc=None;n=0;t1=None
    while (fr is None or fc is None) and n<5000:
        x,k,l=B(x);d=k+l;n+=1
        Pr*=27+2**k;Pc*=coarse(d);D+=d
        if x==1 and t1 is None:t1=n
        if fr is None and Pr<=3**n*2**D:fr=n
        if fc is None and Pc<=48**n:fc=n
    if fr is None:fails_ref.append(x0)
    if fc is None:fails_c.append(x0)
    if t1 is not None and fr is not None and fr>t1: late_r.append((x0,t1,fr))
    if t1 is not None and fc is not None and fc>t1: late_c.append((x0,t1,fc))
print("never fires within 5000 steps: refined",len(fails_ref),"coarse",len(fails_c))
print("refined fires only AFTER reaching 1:",len(late_r),"e.g.",late_r[:3])
print("coarse fires only AFTER reaching 1:",len(late_c),"e.g.",late_c[:3], " max extra steps after reaching 1:",max(f-t for _,t,f in late_c))
