# SPDX-License-Identifier: Apache-2.0

database -open waves -into waves.shm -default
probe -create tb_top -depth all -database waves -memories -all
run
exit
