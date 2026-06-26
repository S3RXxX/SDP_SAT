#!/bin/bash

for n in $(seq 0 110); do
    infile="instances/sdp.$n.inp"
    outfile="out/sdp.$n.out"

    echo "Running instance $n..."
    { time ./src/sdp < "$infile" > "$outfile"; } 2>&1

done