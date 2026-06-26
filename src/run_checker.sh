#!/bin/bash

for n in $(seq 0 110); do
    infile="out/sdp.$n.out"

    if [[ -f "$infile" ]]; then
        echo "Checking instance $n..."
        ./src/checker < "$infile"
    else
        echo "Missing file: $infile"
    fi

done